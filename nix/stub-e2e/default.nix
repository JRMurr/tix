# Type-check fixtures against the generated stubs (`.#stubs`, built by the
# same runtime Nix as `[stubs.generate]`) and compare with expected.txt.
#
# `report` is the inspect output of every fixture; `check` fails when it
# differs from expected.txt. Accept a change with `dev stub-e2e`.
{
  pkgs,
  tix-with-stubs,
}:
let
  report =
    pkgs.runCommand "tix-stub-e2e-report"
      {
        nativeBuildInputs = [ tix-with-stubs ];
      }
      ''
        cp -r ${./fixtures} fixtures
        chmod -R u+w fixtures
        cd fixtures

        for f in $(find . -name '*.nix' | sort); do
          echo "== $f"
          # Type errors exit non-zero; they belong in the report.
          RUST_LOG=error NO_COLOR=1 tix inspect "$f" 2>&1 || true
          echo
        done > $out
      '';

  check = pkgs.runCommand "tix-check-stub-e2e" { } ''
    if ! diff -u ${./expected.txt} ${report}; then
      echo "stub-e2e: output differs from nix/stub-e2e/expected.txt; accept with: dev stub-e2e"
      exit 1
    fi
    touch $out
  '';
in
{
  inherit report check;
}
