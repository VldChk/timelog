# Security policy

## Supported versions

Only the latest minor release of timelog (`timelog-lib` on PyPI) gets
security fixes. Older releases get none: upgrade to the latest release.

## Reporting a vulnerability

Report a vulnerability privately, through GitHub's private vulnerability
reporting: on the repository's Security tab choose "Report a vulnerability",
or open <https://github.com/VldChk/timelog/security/advisories/new>. Please
do not open a public issue for it.

A report should give:

- the `timelog-lib` version or commit, the Python version and build (with or
  without the GIL), and the operating system;
- the smallest program or steps that show the problem;
- what it lets a caller or an attacker do (for example crash the process or
  corrupt memory), and whether it needs a non-default configuration.
