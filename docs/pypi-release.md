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
python -m pip install --upgrade pip build twine
python -m build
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

`packaging-pr.yml` runs on pull requests and performs:

1. `python -m build --sdist`
2. representative Linux wheel builds via `cibuildwheel` (`cp313-manylinux_x86_64`,
   `cp314t-manylinux_x86_64`, and `cp314t-manylinux_aarch64`)
3. `twine check dist/*`
4. wheel install + `python/tests` + smoke script

### TestPyPI Release Workflow

Trigger `.github/workflows/release-testpypi.yml` manually (`workflow_dispatch`):

1. build sdist on Ubuntu
2. build wheels on Linux/macOS/Windows
3. collect artifacts into `dist/`
4. run `twine check dist/*`
5. publish to TestPyPI with OIDC trusted publishing

### PyPI Release Workflow

`release-pypi.yml` triggers on git tags `v*`.

1. verify tag version matches `pyproject.toml` (`vX.Y.Z` <-> `project.version`)
2. build sdist + full wheel matrix
3. run `twine check dist/*`
4. publish to PyPI with OIDC trusted publishing

## Wheel Policy

Build matrix is defined in `pyproject.toml` under `[tool.cibuildwheel]`.

1. Regular CPython: `cp312`, `cp313`, `cp314` on Linux, macOS, and Windows.
2. Free-threaded CPython: `cp314t` on Linux (`manylinux_x86_64`,
   `manylinux_aarch64`) only until macOS/Windows cp314t runners are required CI.
3. Skip: `cp313t`, `pp*`, `*-musllinux_*`
4. Linux arches: `x86_64`, `aarch64`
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
   - environment (if enforced):
     - `testpypi`
     - `pypi`
3. Confirm GitHub workflow permissions include `id-token: write`.
4. Perform first publish to TestPyPI and validate install.
5. Publish the release tag matching `pyproject.toml` to publish to PyPI.

## Release Operator Commands

Create and push a release tag:

```bash
version="$(python - <<'PY'
import tomllib
print(tomllib.load(open("pyproject.toml", "rb"))["project"]["version"])
PY
)"
git tag "v${version}"
git push origin "v${version}"
```

Run TestPyPI release before first production publish:

1. Open Actions in GitHub.
2. Run `Release (TestPyPI)` workflow manually.
3. Validate `pip install -i https://test.pypi.org/simple timelog-lib`.
