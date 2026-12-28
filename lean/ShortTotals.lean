import ShortCorrect
namespace Division.Short
open Binary
set_option maxHeartbeats 800000
variable {N T G U O X C B c r h l a pi d δ : Int} {two : Bool}

def term (two : Bool) (N B : Int) := if two then rn N B else B

def smallCost (two : Bool) (G : Int) := if two then G else 0

structure Totals (G U O X C B a Q J : Int) (two : Bool) : Prop where
  size : Q ≤ 4*U
  rough : J ≤ 5*G+smallCost two G
  small : O+4*U ≤ X → 2*X ≤ 3*O →
    (U ≤ 2*mag a → J ≤ 4*G+smallCost two G) ∧
    (2*mag a < U → 2*J ≤ 9*G+2*smallCost two G)
  close : mag B ≤ U → mag (C-X) ≤ U →
    Q ≤ 3*U ∧ 2*J ≤ 8*G+smallCost two G ∧ (U ≤ 2*mag a → 2*J ≤ 7*G+smallCost two G)
  exactC : C=X → Q ≤ 3*U ∧ J ≤ 4*G

theorem totals (s : Scale N T G U O) (n : 16 ≤ N)
    (xl : O ≤ X) (xu : X ≤ 2*O-2*U) (gx : 2*U ∣ X)
    (cu : C < 2*O) (cx : mag (C-X) ≤ 2*U) (bb : mag B ≤ 2*U)
    (bv : mag (term two N B) ≤ 2*U)
    (cv : mag (C+term two N B-X) ≤ 3*U)
    (thin : 2*X ≤ 3*O → 2*mag (term two N B) ≤ 3*U)
    (wa : Word N a) (ba : mag a ≤ U)
    (rc : rn N C = c) (rr : rn N (C-c+term two N B) = r) (hl : fast N c r = (h,l))
    (rp : rn N (X-h) = pi)
    (rd : rn N (a-l) = d) (rδ : rn N (pi+d) = δ) :
    pi=X-h ∧ Totals G U O X C B a (mag δ) (mag (C+B-h-l)+costs a l pi d δ) two := by
  have p := mkProduct s n xl xu gx cu cx bv cv rc rr hl
  have j := adjust s p gx wa ba rp rd rδ
  have z := s.large n
  have sc : 0 ≤ smallCost two G := by unfold smallCost; split <;> omega
  have prod : mag (C+B-h-l) ≤ mag (C+term two N B-h-l)+smallCost two G := by
    have b := (bound s.n s.pg.twice (scale_mul 2 s.gu) bb).1
    have := bounds (B-rn N B)
    cases two <;> simp only [term,smallCost,if_true,Bool.false_eq_true,if_false] <;> unfold mag at * <;> omega
  have je := j.total
  have pe := p.err
  refine ⟨j.exactPi,j.size,by omega,?_,?_,?_⟩
  · intro x4 xm
    by_cases w : mag r < 2*U
    · have := p.mid' w; constructor <;> intro <;> omega
    have := rng (show mag l ≤ U by exact p.small)
    constructor
    · intro ab; have := j.paired ab (by omega); omega
    · intro ab
      have m := p.thin x4 xm (thin xm) (by omega)
      have := j.small (by unfold mag at ab m ⊢; omega)
      omega
  · intro b e
    have v : mag (term two N B) ≤ U := by
      cases two
      · exact b
      · exact (bound s.n s.pg s.gu b).2
    have t := rng v
    have q := rng e
    have f := rng p.e
    have m := p.mid (by unfold mag; omega)
    have prod' : 2*mag (C+B-h-l) ≤ 2*mag (C+term two N B-h-l)+smallCost two G := by
      have b' := (bound s.n s.pg s.gu b).1
      have := bounds (B-rn N B)
      cases two <;> simp only [term,smallCost,if_true,Bool.false_eq_true,if_false] <;> unfold mag at * <;> omega
    refine ⟨j.close (by unfold mag; omega),by omega,?_⟩
    intro ab
    by_cases w : mag r < U
    · have := p.tiny w; omega
    have := j.paired ab (by omega); omega
  · intro eq
    have b := rng bv
    have wx : Word N X := ⟨_,s.pu.twice,gx,by rw [scale_mul 2 s.uo]; unfold mag; omega⟩
    have ec : c=X := by rw [←rc,eq,wx.fix s.n]
    have er : r=rn N B := by
      rw [←rr,eq,ec,Int.sub_self,Int.zero_add]
      cases two
      · rfl
      · exact (rounded s.n B).fix s.n
    have g := (bound s.n s.pg.twice (scale_mul 2 s.gu) bb).1
    have h' := p.sum
    refine ⟨j.close (by unfold mag; omega),?_⟩
    rw [show C+B-h-l=B-rn N B by omega]; omega
#print axioms totals
end Division.Short
