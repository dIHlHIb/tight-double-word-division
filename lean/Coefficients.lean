import Main
import AwayMain
import ShortMain

namespace Division

/-- Sharp error coefficients for corrected double-word division. Each
conjunct gives a strict bound at all precisions p ≥ 4, and violations of
every smaller positive rational bound at every sufficiently large p.
The first case also asserts agreement of DWDivDW1 and DWDivDW2. -/
def SharpCoefficients : Prop :=
  SharpSigned ∧
  (⟨9, Away.valid, Away.compute⟩ : Model).Sharp ∧
  (⟨10, valid, Short.compute true⟩ : Model).Sharp ∧
  (⟨9, valid, Short.compute false⟩ : Model).Sharp

theorem coefficients : SharpCoefficients :=
  ⟨sharpSigned, Away.result, Short.fp2, Short.fp3⟩

#print axioms coefficients
end Division
