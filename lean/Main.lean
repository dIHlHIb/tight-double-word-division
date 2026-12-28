import Signed
namespace Division
open Binary
/-- For every smaller positive rational, at every sufficiently large
precision a normalized input and admissible grids beat that coefficient.
The strict upper bound and agreement hold for every admissible grid. -/
def SharpSigned : Prop := SignedUpper ∧
  ∀ A B : Int, 0 < A → 0 < B → 2*A < 17*B →
    ∃ P, ∀ p : Nat, P ≤ p → let N := radix p
      ∃ S R x a y b, Pow S ∧ Pow R ∧ x ≠ 0 ∧ y ≠ 0 ∧ valid N x a ∧ valid N y b ∧
        Enough N S R x a y b ∧ Correct N S R x a y b ∧
        (let q := compute false N S R x a y b
         A*(mag (x+a)*(S*R)) < B*(N*N*mag ((q.z+q.w)*(y+b)-(x+a)*(S*R))))

theorem sharpSigned : SharpSigned := by
  refine ⟨signedUpper,fun A B _ pb lt => ?_⟩
  obtain ⟨P,h⟩ := all_precisions A B pb lt
  refine ⟨P+4,fun p hp => ?_⟩
  obtain ⟨x,a,y,b,l,u,yl,yu,vx,vy,f,_,beat⟩ := h p (by omega)
  let N := radix p
  let R := N*N
  have pr : Pow R := (pow_radix p).mul (pow_radix p)
  have xp : 0 < x := Int.lt_of_lt_of_le pr.pos l
  have yp : 0 < y := Int.lt_of_lt_of_le pr.pos yl
  have eq : compute false N R R x a y b = run false N R x a y b := by
    simp only [compute,run,signedDiv,if_neg (by omega : ¬y < 0)]
  have fine : Enough N R R x a y b := by
    unfold Enough; rw [eq,posmag (Int.le_of_lt yp),posmag (Int.le_of_lt (Int.mul_pos xp pr.pos))]
    exact f
  have ok := (signedUpper p (by omega) x a y b (by omega) (by omega) vx vy).2 R R pr pr fine
  have nn : 0 ≤ x+a := by
    by_cases g : 0 ≤ x+a
    · exact g
    have t := rn_le (scales p 0 (by omega)).n (Word.zero (scales p 0 (by omega)).n)
      (show x+a ≤ 0 by omega)
    rw [vx.2.2] at t; omega
  refine ⟨R,R,x,a,y,b,pr,pr,by omega,by omega,vx,vy,fine,ok,?_⟩
  rw [eq,posmag nn]; exact beat
#print axioms sharpSigned
end Division
