#!/bin/sh
# Compile a fresh copy of the Lean sources and check what the proofs depend on.
# Needs Lean 4.19.0 on PATH, or its absolute path in LEAN. No downloads.
set -eu
case "$0" in */*) cd "${0%/*}" ;; esac
export LC_ALL=C LEAN_NUM_THREADS=1
LEAN=${LEAN:-lean}
case "$("$LEAN" --version)" in
    *"version 4.19.0,"*) ;;
    *) echo "Use Lean 4.19.0 or set LEAN to its absolute path." >&2; exit 1 ;;
esac

modules='Binary Fast Scale Evaluation Division Multiply Trial Connect Correction Last Estimate Margins Facts Above Upper Values Checks FamilyTrace Even Sharp Limit Odd Both Coordinates Rescale Signs Transform Signed Main ShortSpec ShortTrace ShortGap ShortFamily ShortSharp Away AwayTrace AwayGap AwayFamily AwaySharp Uniform ShortProduct ShortCorrect ShortTotals ShortFacts ShortEstimate ShortMargins ShortUpper ShortMain AwayGrid AwayFast AwayTrial AwayLast AwaySparse AwayProduct AwayAdjust AwayFacts AwayEstimate AwayUpper AwayScale AwayMain Coefficients'
main='Division.upper Division.check53 Division.upperFine Division.example4 Division.fraction53 Division.equal Division.Cells.trace Division.cells Division.gap Division.familyLower Division.least Division.sharpSigned Division.signedUpper Division.fullLimit Division.Short.sharp Division.Away.sharp Division.Short.upper Division.Away.upper Division.Short.fp2 Division.Short.fp3 Division.Away.result Division.coefficients'

banned='sorry|sorryAx|admit|axiom|unsafe|unsafeCast|implemented_by|extern|opaque|partial'
banned="$banned|native_decide|ofReduceBool|ofReduceNat|notation|infix|infixl|infixr|postfix|prefix"
banned="$banned|syntax|macro|macro_rules|elab|elab_rules|run_tac|run_cmd|initialize|builtin_initialize"
if grep -nE "(^|[^[:alnum:]_])($banned)([^[:alnum:]_]|$)" lean/*.lean; then
    echo "Unexpected Lean construct." >&2
    exit 1
else
    test "$?" -eq 1 || exit 1
fi

work=$(mktemp -d "$PWD/lean-check.XXXXXX")
cleanup() {
    cd "$work/.."
    rm -f "$work"/*.lean "$work"/*.olean "$work"/output "$work"/reports
    rmdir "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
cp lean/*.lean "$work/"
cd "$work"
export LEAN_PATH=.
set -- *.lean
count=$#
set -- $modules
test "$#" -eq "$count" || { echo "Unexpected source count." >&2; exit 1; }
: >reports
for mod in $modules; do
    echo "Checking $mod"
    if ! "$LEAN" -j1 -o "$mod.olean" "$mod.lean" >output 2>&1; then
        cat output
        exit 1
    fi
    cat output
    cat output >>reports
    awk '
        /warning:|sorry|admit/ {bad = 1}
        /depends on axioms:/ {
            sub(/^.*depends on axioms: /, "")
            if ($0 !~ /^\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/)
                bad = 1
        }
        END {exit bad ? 1 : 0}
    ' output || { echo "Unexpected diagnostic or dependency in $mod" >&2; exit 1; }
done
for name in $main; do
    grep -qE "^'$name' (depends on axioms:|does not depend on any axioms)" reports ||
        { echo "Missing axiom report for $name" >&2; exit 1; }
done
echo "Lean checks passed."
