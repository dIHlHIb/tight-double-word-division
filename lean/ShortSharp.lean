import ShortFamily
namespace Division.Short
open Binary

theorem example_at (two odd : Bool) {p k : Nat} (p4 : 4 ≤ p)
    (shape : p = k+k+(if odd then 5 else 4)) (hk : 7 ≤ k)
    (A b : Int) (pb : 0 < b) (lt : A < K two*b) (big : 32*b ≤ radix k) :
    ∃ x a y b', Beats two A b p x a y b' := by
  have h : 128 ≤ radix k := radix_ge (k:=7) hk
  have div : 8 ∣ radix k := (pow_radix 3).dvd (pow_radix k) (by change 8 ≤ radix k; omega)
  have e : radix p = N odd (radix k) := by
    rw [shape]
    unfold N radix
    rw [Nat.pow_add,Nat.pow_add,Int.ofNat_mul,Int.ofNat_mul,Int.mul_comm]
    cases odd <;> rfl
  exact ⟨_,_,_,_,(data odd two _ h div).beats p4 e pb lt big (gap odd two _ h)⟩

/-- Both product orders fail every smaller coefficient for all large p. -/
theorem sharp : Sharp := by
  intro two A b pb lt
  let L := (32*b).toNat+7
  refine ⟨2*L+4,fun p hp => ?_⟩
  let k := (p-4)/2
  have large : L ≤ k := by unfold k; omega
  have h : 7 ≤ k := by unfold L at large; omega
  have big : 32*b ≤ radix k := by
    have := Nat.lt_two_pow_self (n:=k)
    unfold radix; unfold L at large; omega
  have cases : p = k+k+4 ∨ p = k+k+5 := by unfold k; omega
  rcases cases with e|e
  · exact example_at two false (by omega) e h A b pb lt big
  · exact example_at two true (by omega) e h A b pb lt big
#print axioms sharp
end Division.Short
