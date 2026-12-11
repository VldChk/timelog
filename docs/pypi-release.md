# PyPI Release Guide (`timelog-lib`)

This guide covers packaging, testing, and publishing Timelog as the
distribution `timelog-lib` while preserving runtime imports:

```python
from timelog import Timelog
```

## Package Identity

1. Distribution name: `timelog-lib`
2. Import package: `timelog`
3. The version lives only in `pyproject.toml` (`[project] version`); release
   tags must use the matching `vX.Y.Z` form. To bump it, edit `pyproject.toml`
   only: CMake reads it at configure time (the leading `X.Y.Z` becomes the CMake
   project version) and the extension reports it as
   `timelog._timelog.__version__`.

## Local Packaging Commands

Build source + wheel artifacts:

```bash
python -m pip install -c .github/release-requirements.txt build twine
PIP_CONSTRAINT=.github/build-requirements.txt python -m build
python -m twine check dist/*
```

Build only source distribution:

```bash
python -m build --sdist
```

Build only wheel:

```bash
python -m build --wheel
```

## Local Install Validation

Wheel install smoke test:

```bash
python -m venv .venv-wheel-smoke
source .venv-wheel-smoke/bin/activate
python -m pip install --upgrade pip
python -m pip install dist/timelog_lib-*.whl
python -c "import timelog; from timelog import Timelog; print(timelog.__version__)"
```

Quick runtime check:

```bash
python - <<'PY'
from timelog import Timelog
log = Timelog()
log.append(1, "ok")
assert list(log[1:2]) == [(1, "ok")]
log.close()
print("smoke-pass")
PY
```

Source distribution install smoke test:

```bash
python -m venv .venv-sdist-smoke
source .venv-sdist-smoke/bin/activate
python -m pip install --upgrade pip
python -m pip install dist/timelog_lib-*.tar.gz
python -c "import timelog; from timelog import Timelog; print('sdist-pass')"
```

## CI Workflows

1. `.github/workflows/packaging-pr.yml`
2. `.github/workflows/release-testpypi.yml`
3. `.github/workflows/release-pypi.yml`

### Packaging PR Workflow

`packaging-pr.yml` runs on pull requests and on pushes to `main`:

1. `python -m build --sdist`, then `demo/ci/validate_matrix.py sdist-check`: the sdist holds only what builds and
   tests the package (cp313 leg)
2. representative Linux wheel builds via `cibuildwheel` (`cp313-manylinux_x86_64`,
   `cp314t-manylinux_x86_64`, and `cp314t-manylinux_aarch64` on the native arm runner `ubuntu-24.04-arm`)
3. `twine check dist/*` and the hardening check of each wheel
4. wheel install + `python/tests` + smoke script (x86_64 legs)
5. sdist install in a fresh venv + `python/tests` (cp313 leg)

### TestPyPI Release Workflow

Trigger `.github/workflows/release-testpypi.yml` manually (`workflow_dispatch`) on the branch to rehearse, a release
branch before its merge included. It has the gates of the PyPI workflow but the two that read a tag:

1. `tests-pr.yml` and `sanitizers.yml` run as called workflows on the dispatched commit
2. build the sdist on Ubuntu, `twine check` it, install it in a fresh venv and run `python/tests -m "not stress"`
3. build wheels on Linux x86_64 and arm64, macOS and Windows runners, each Linux runner its own arch; `cibuildwheel`
   runs `python/tests` against each wheel, all but the durability slice, which `tests-pr.yml` runs from source
4. publish to TestPyPI with OIDC trusted publishing, in the environment `testpypi`, only when 1 to 3 passed

### PyPI Release Workflow

`release-pypi.yml` triggers on git tags `v*`.

1. `verify-tag-version` checks that the tagged commit is on `main` (`git merge-base --is-ancestor`) and that the tag
   is `v` followed by `project.version` from `pyproject.toml`
2. then, on the tagged commit: `tests-pr.yml` and `sanitizers.yml` as called workflows, the sdist job and the wheel
   builds, as in the TestPyPI workflow
3. `publish-pypi` starts only when those four jobs passed, in the environment `pypi`; it is the only job with
   `id-token: write` and runs no command of its own: the publish action checks each file's metadata, then uploads
   with OIDC trusted publishing

## Wheel Policy

Build matrix is defined in `pyproject.toml` under `[tool.cibuildwheel]`.

1. Regular CPython: `cp312`, `cp313`, `cp314`, `cp315` on Linux, macOS, and Windows.
2. Free-threaded CPython: `cp314t` on Linux (`manylinux_x86_64`,
   `manylinux_aarch64`) only until macOS/Windows cp314t runners are required CI.
3. The `build` selector names only the targets above, so `cp313t`, `cp315t` and PyPy never build; `skip = "*-musllinux_*"`
   drops musl.
4. Linux arches: `x86_64` and `aarch64`, each built and tested natively on a runner of its arch,
   `ubuntu-latest` and `ubuntu-24.04-arm` (`archs = ["auto64"]`)
5. macOS arches: `x86_64`, `arm64`
6. Windows arch: `AMD64`

## Trusted Publishing Checklist

Complete these once per registry:

1. Ensure your PyPI and TestPyPI accounts have verified email and 2FA enabled.
2. In each index project settings, configure GitHub trusted publisher:
   - owner: `VldChk`
   - repository: `timelog`
   - workflow:
     - `release-testpypi.yml` for TestPyPI
     - `release-pypi.yml` for PyPI
   - environment, which the publish job always names:
     - `testpypi`
     - `pypi`

   Each publisher must name its workflow and its environment. A publisher with no environment accepts a job that names
   none, which skips the reviewer.
3. Only the publish jobs ask for `id-token: write`; every other job, the called workflows included, runs with
   `contents: read`.

## Repository Settings

The release relies on these GitHub settings, which no file holds:

1. Environment `pypi`: required reviewer `VldChk` with "Prevent self-review" off, since one maintainer both tags and
   approves; deployment branches and tags: selected, the tag pattern `v*` only.
2. Environment `testpypi`: required reviewer `VldChk` with "Prevent self-review" off.
3. A tag ruleset on `refs/tags/v*` that restricts creations, updates and deletions, with the admin role as its only
   bypass actor.
4. The two rulesets on `main` that `docs/CI_TESTS.md` describes: a change reaches `main` only through a pull request
   whose required checks pass.
5. The Actions policy: selected actions, GitHub-owned on, verified off, SHA pinning required, with the patterns
   `pypa/gh-action-pypi-publish@*`, `codecov/codecov-action@*` and `deadsnakes/action@*`.
   Add a pattern when a workflow adds a third-party action.

## Release Operator Commands

1. On a branch, set the new version in `pyproject.toml` and name it in the release notes' heading: rename `Unreleased`
   to it, or drop the heading's `(unreleased, ...)` mark. The tag's first job fails while the top entry's heading is
   not exactly `## <version>`, or while it holds `TBD`.
   To rehearse, dispatch `Release (TestPyPI)` on that branch, then check
   `pip install -i https://test.pypi.org/simple timelog-lib`. A second rehearsal at one version fails at upload.
2. Open a pull request and merge it once its required checks pass.
3. Wait until every workflow run of the merge commit on `main` is green.
4. Tag that commit of `main`, signed, and push the tag:

```bash
git fetch origin
git switch --detach origin/main  # main's head: the merge commit of step 2, if nothing landed since
version="$(python -c 'import tomllib; print(tomllib.load(open("pyproject.toml", "rb"))["project"]["version"])')"
git tag -s "v${version}" -m "timelog-lib ${version}"
git push origin "v${version}"
```

5. `Release (PyPI)` runs on the tag. Once every other job has passed, `publish-pypi` waits for the reviewer that
   item 1 of "Repository Settings" names: approve the deployment.
