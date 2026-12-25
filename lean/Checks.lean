import Upper
import Values

namespace Division
open Binary

theorem fastGrid {N G x y : Int} (n : Prec N) (h : Pow G)
    (u : G ∣ x) (v : G ∣ y) :
    G ∣ (fast N x y).1 ∧ G ∣ (fast N x y).2 := by
  have a := round_grid n h (Int.dvd_add u v)
  exact ⟨a, round_grid n h (Int.dvd_sub v (round_grid n h (Int.dvd_sub a u)))⟩

/-- One additional input bit suffices even for the last, possibly tiny, quotient. -/
theorem fine {N T G R O x a y b : Int} (s : Scale N T G R O)
    (extra : 2*N ≤ G) (i : Input N G R x a) (j : Input N G R y b) :
    Fine N R x a y b := by
  let q := run false N R x a y b
  have z := s.sizes
  have dt : G ∣ q.t := (trial s i.lo i.hi j.lo j.hi j.gr rfl).grid
  have dy := dm dt y
  have dc : G ∣ q.c := round_grid s.n s.pg dy
  have de : G ∣ q.e := Int.dvd_sub dy dc
  have dv : G ∣ q.v := round_grid s.n s.pg (dm dt b)
  have sf := fastGrid s.n s.pg dc dv
  have hl := fastGrid s.n s.pg sf.1 (round_grid s.n s.pg (Int.dvd_add sf.2 de))
  have dpi : G ∣ q.pi := round_grid s.n s.pg (Int.dvd_sub (dm (base s.du) x) hl.1)
  have dd : G ∣ q.d := round_grid s.n s.pg (Int.dvd_sub (dm (base s.du) a) hl.2)
  have dδ : G ∣ q.delta := round_grid s.n s.pg (Int.dvd_add dpi dd)
  have bound : N*y ≤ G*R := by
    have e := Int.mul_le_mul_of_nonneg_left (show y ≤ 2*R by have := j.hi; omega)
      (Int.le_of_lt s.n.pos)
    rw [Int.mul_left_comm, ←Int.mul_assoc] at e
    exact Int.le_trans e (scaleSum (Int.le_of_lt s.pu.pos) extra)
  refine ⟨Int.le_trans bound (scaleSum (Int.le_of_lt s.pu.pos) (by have := i.lo; omega)), ?_⟩
  by_cases a0 : q.delta = 0
  · exact .inl a0
  right
  change N*y ≤ mag (q.delta*R)
  rw [magMul _ (Int.le_of_lt s.pu.pos)]
  exact Int.le_trans bound (scaleSum (Int.le_of_lt s.pu.pos)
    (Int.le_of_dvd (by unfold mag; omega) (absD dδ)))

theorem upperFine (p k : Nat) (hp : 4 ≤ p) (hk : 1 ≤ k) :
    let N := radix p
    let R := N*N*radix k
    ∀ x a y b : Int, R ≤ x → x < 2*R → R ≤ y → y < 2*R →
      valid N x a → valid N y b →
      Fine N R x a y b ∧
      run true N R x a y b = run false N R x a y b ∧
      2*N*N*errorNumerator R x a y b (run false N R x a y b) < 17*(x+a)*(R*R) := by
  have h := upper p k hp
  have s := scales p k (by omega)
  have e := Int.mul_le_mul_of_nonneg_left (radix_ge hk) (Int.le_of_lt s.n.pos)
  change radix p * 2 ≤ _ at e
  rw [Int.mul_comm (radix p) 2] at e
  dsimp only at h ⊢
  rw [Int.mul_assoc] at h ⊢
  intro x a y b xl xu yl yu vx vy
  have f := fine s e (input s xl xu vx) (input s yl yu vy)
  exact ⟨f,h x a y b xl xu yl yu vx vy f⟩

theorem validOfFixed {N x a : Int} (n : Prec N)
    (h : rn N x = x ∧ rn N a = a ∧ rn N (x+a) = x) : valid N x a := by
  have u := rounded n x
  have v := rounded n a
  rw [h.1] at u
  rw [h.2.1] at v
  exact ⟨u,v,h.2.2⟩

set_option maxRecDepth 4096 in
/-- A nonzero correction at the lower precision endpoint. -/
theorem example4 :
    valid 16 512 16 ∧ valid 16 576 (-24) ∧
    512 ≤ (512:Int) ∧ (512:Int) < 2*512 ∧ 512 ≤ (576:Int) ∧ (576:Int) < 2*512 ∧
    Fine 16 512 512 16 576 (-24) ∧
    (run false 16 512 512 16 576 (-24)).g ≠ 0 := by
  have n : Prec 16 := ⟨by decide, by decide⟩
  refine ⟨validOfFixed n ?_, validOfFixed n ?_, ?_⟩ <;>
    (try simp -zeta only [Fine,run,fast,divide,rn,checkStep]) <;> decide +kernel

set_option maxRecDepth 4096 in
/-- The particular integers in section 8. The fraction is the error in units of u². -/
theorem fraction53 :
    let N := radix 53
    let R := N*N
    let (x,a,y,b) := family N 47453132 47453134 142359401 545568930
    let q := run false N R x a y b
    R ≤ x ∧ x < 2*R ∧ R ≤ y ∧ y < 2*R ∧
    valid N x a ∧ valid N y b ∧ Fine N R x a y b ∧
    errorNumerator R x a y b q * N*N * 40564820062143002744143459754927 =
      344800955093112487801572501222978 * (x+a) * (R*R) := by
  have n : Prec (radix 53) := (scales 53 0 (by decide)).n
  dsimp only [family]
  refine ⟨?_,?_,?_,?_,validOfFixed n ?_,validOfFixed n ?_,?_⟩ <;>
    (try simp -zeta only [Fine,run,fast,divide,rn,checkStep]) <;> decide +kernel

#print axioms fine
#print axioms upperFine
#print axioms example4
#print axioms fraction53
end Division
