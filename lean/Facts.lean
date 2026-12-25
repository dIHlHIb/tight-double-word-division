import Margins
namespace Division
open Binary
set_option linter.unusedVariables false
variable {N T G R O x a y b : Int} {q : Trace}
def Ordinary (G R a : Int) (B : Int) := G < 2*mag a ∧ G*R < 2*mag B

structure Facts (N T G R O x a y b : Int) (q : Trace) : Prop where
  s : Scale N T G R O
  n : 16 ≤ N
  i : Input N G R x a
  j : Input N G R y b
  tr : Trial G R x y q.t
  prod : ProductData N (G*G) (G*R) (R*R) (x*R) (y*q.t) (b*q.t) q.v q.h q.l
  corr : Correction (G*G) (G*R) (a*R) q.l q.pi q.d q.delta
  pi : q.pi=x*R-q.h
  out : q.z+q.w=q.t*R+q.g
  pc : 2*costP R y b q ≤ 3*(G*G)
  fc : costF R a q ≤ 3*(G*G)
  dep : Ordinary G R a (b*q.t) → costF R a q ≤ 2*(G*G)
  exc : R < x → mag (q.pi+q.d) ≤ 3*(G*R) → 2*costF R a q ≤ 5*(G*G)
  hc : costH R y q ≤ 2*y*(G*G)
  ht : mag q.delta ≤ 2*G*y → costH R y q ≤ y*(G*G)
  rv : rn N (b*q.t)=q.v
  runEq : q=run false N R x a y b

theorem facts (s : Scale N T G R O) (n : 16 ≤ N) (i : Input N G R x a) (j : Input N G R y b) :
    Facts N T G R O x a y b (run false N R x a y b) := by
  let q := run false N R x a y b
  have w := liftScale s
  have z := s.large n
  have tr : Trial G R x y q.t := (connected s n i j).1
  have p : ProductData N (G*G) (G*R) (R*R) (x*R) (y*q.t) (b*q.t) q.v q.h q.l :=
    (connected s n i j).2
  have r : q.pi=x*R-q.h ∧ G*R ∣ q.pi ∧ mag q.pi ≤ 3*(G*R) := exactPi s n i j
  have rr := Int.le_of_lt s.pu.pos
  have ha := scaleSum rr i.low
  rw [←magMul a rr] at ha
  have wa : Word N (a*R) := by
    obtain ⟨d,u,v,b⟩ := i.fmt
    refine ⟨_,u.mul s.pu,factor v,?_⟩
    rw [magMul _ rr,←Int.mul_assoc]; exact scaleSum rr b
  have cr := correct w p ha r.1 r.2.1 (d:=q.d) (δ:=q.delta) rfl rfl
  have g := last s n tr j cr.bδ (g:=q.g) rfl
  have f : 2*costP R y b q ≤ 3*(G*G) := by
    unfold costP
    rw [Int.mul_add, Int.mul_comm q.t y, Int.mul_comm q.t b,
      show y*q.t+b*q.t-q.h-q.l = -(q.h+q.l-y*q.t-b*q.t) by omega,
      show ∀ z, mag (-z)=mag z from by intro z; unfold mag; omega]
    exact p.fine
  change Facts N T G R O x a y b q
  refine ⟨s,n,i,j,tr,p,cr,r.1,g.2.2,f,?_,?_,?_,g.1,g.2.1,rfl,rfl⟩
  · unfold costF costs; have := cr.e; have := cr.f; omega
  · intro t
    have u := Int.mul_lt_mul_of_pos_right t.1 s.pu.pos
    rw [Int.mul_assoc,←magMul _ rr] at u
    exact dependent w p wa ha r.2.1 rfl rfl cr u t.2
  · intro l
    have m := Int.mul_lt_mul_of_pos_right l s.pu.pos
    have d : 2*(G*R) ∣ x*R := by rw [←Int.mul_assoc]; exact factor i.gr
    exact exceptional w p m d r.1 r.2.1 r.2.2 cr

theorem Facts.ok (f : Facts N T G R O x a y b q) {i j k : Int}
    (pc : 2*(costP R y b q+costF R a q) ≤ i*(G*G))
    (hc : costH R y q ≤ j*y*(G*G)) (dc : 2*mag q.delta ≤ k*G)
    (m : Margin G R (x+a) y i j k) : Safe G R x a y b q :=
  criterion f.s.pg.pos f.s.pu.pos (Int.lt_of_lt_of_le f.s.pu.pos f.j.lo) f.j.low f.pi f.out pc hc dc m

/-- Equation (B). The first bound keeps the pre-rounding sum. -/
theorem Facts.budget (f : Facts N T G R O x a y b q) {d : Int}
    (e : 2*mag (x*R-y*q.t) ≤ d*G) :
    2*mag (q.pi+q.d) ≤ (2*R+d+2*q.t+4*G)*G ∧
    2*mag q.delta ≤ (2*R+d+2*q.t+8*G)*G ∧
    (¬Ordinary G R a (b*q.t) →
      (2*mag (q.pi+q.d) ≤ (R+d+2*q.t+4*G)*G ∧
       2*mag q.delta ≤ (R+d+2*q.t+8*G)*G) ∨
      (2*mag (q.pi+q.d) ≤ (3*R+d+4*G)*G ∧
       2*mag q.delta ≤ (3*R+d+8*G)*G)) := by
  have z := f.s.large f.n
  have r := Int.le_of_lt f.s.pu.pos
  have v : mag q.v ≤ G*q.t := by rw [←f.rv]; exact (f.tr.low f.s f.j).2
  have h : mag (a*R) ≤ G*R := by rw [magMul a r]; exact scaleSum r f.i.low
  have pre : 2*mag (q.pi+q.d) ≤ d*G+2*mag (a*R)+2*mag q.v+4*(G*G) := by
    have pi := f.pi; have := rng f.prod.sum; have := rng f.corr.e
    have := bounds (a*R); have := bounds q.v; have := bounds (x*R-y*q.t)
    have := bounds (q.pi+q.d); omega
  have u : mag q.delta ≤ mag (q.pi+q.d)+2*(G*G) := by
    have := rng f.corr.f; have := bounds (q.pi+q.d); have := bounds q.delta; omega
  refine ⟨?_,?_,?_⟩
  · clear e; (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
  · clear e; (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
          Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
          Int.mul_left_comm, Int.mul_comm] at * <;>
        (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
          Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
          Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
          Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
          Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
          Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
          Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
          Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
          Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
          Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
          Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
          Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
          Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
          Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
          Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
          Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
          Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
          Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
          Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
          Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
          Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
  intro t
  by_cases k : G < 2*mag a
  · have l : 2*mag (b*q.t) ≤ G*R := by
      by_cases j : G*R < 2*mag (b*q.t)
      · exact False.elim (t ⟨k,j⟩)
      omega
    have g := f.s.gu
    obtain ⟨m,pm⟩ := f.s.pu
    cases m with
    | zero => change R = 1 at pm; omega
    | succ m =>
      let R' := radix m
      have hR : R = 2*R' := by rw [pm,Nat.pow_succ,Int.natCast_mul]; unfold R' radix; omega
      have e' : G*R=2*(G*R') := by rw [hR,Int.mul_left_comm]
      have pw := f.s.pg.mul (pow_radix m)
      have w : Word N (G*R') := ⟨_,pw,Int.dvd_refl _,by
        have p : 0 < G*R' := pw.pos
        have := Int.mul_le_mul_of_nonneg_right f.n (Int.le_of_lt p)
        change mag (G*R') ≤ N*(G*R'); rw [posmag (Int.le_of_lt p)]; omega⟩
      have vt : mag q.v ≤ G*R' := by rw [←f.rv,mag_rn f.s.n]; exact rn_le f.s.n w (by omega)
      have v2 : 2*mag q.v ≤ G*R := by omega
      right
      clear e e' hR
      constructor <;> (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
              Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
              Int.mul_left_comm, Int.mul_comm] at * <;>
            (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
              Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
              Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
              Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
              Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
              Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
              Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
              Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
              Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
              Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
              Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
              Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
              Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
              Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
              Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
              Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
              Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
              Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
              Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
              Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
              Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
  · have h' := scaleSum r (show 2*mag a ≤ G by omega)
    rw [Int.mul_assoc,←magMul a r] at h'
    left
    clear e
    constructor <;> (simp only [Int.add_mul, Int.mul_add, Int.sub_mul,
            Int.mul_sub, Int.mul_assoc, Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero,
            Int.mul_left_comm, Int.mul_comm] at * <;>
          (try simp only [Int.reduceMul, Int.mul_comm _ (26:Int), Int.mul_left_comm _ (26:Int),
            Int.mul_comm _ (31:Int), Int.mul_left_comm _ (31:Int),
            Int.mul_comm _ (20:Int), Int.mul_left_comm _ (20:Int),
            Int.mul_comm _ (2:Int), Int.mul_left_comm _ (2:Int),
            Int.mul_comm _ (3:Int), Int.mul_left_comm _ (3:Int),
            Int.mul_comm _ (4:Int), Int.mul_left_comm _ (4:Int),
            Int.mul_comm _ (5:Int), Int.mul_left_comm _ (5:Int),
            Int.mul_comm _ (6:Int), Int.mul_left_comm _ (6:Int),
            Int.mul_comm _ (7:Int), Int.mul_left_comm _ (7:Int),
            Int.mul_comm _ (8:Int), Int.mul_left_comm _ (8:Int),
            Int.mul_comm _ (9:Int), Int.mul_left_comm _ (9:Int),
            Int.mul_comm _ (10:Int), Int.mul_left_comm _ (10:Int),
            Int.mul_comm _ (11:Int), Int.mul_left_comm _ (11:Int),
            Int.mul_comm _ (12:Int), Int.mul_left_comm _ (12:Int),
            Int.mul_comm _ (13:Int), Int.mul_left_comm _ (13:Int),
            Int.mul_comm _ (14:Int), Int.mul_left_comm _ (14:Int),
            Int.mul_comm _ (15:Int), Int.mul_left_comm _ (15:Int),
            Int.mul_comm _ (16:Int), Int.mul_left_comm _ (16:Int),
            Int.mul_comm _ (17:Int), Int.mul_left_comm _ (17:Int),
            Int.mul_comm _ (32:Int), Int.mul_left_comm _ (32:Int),
            Int.mul_comm _ (34:Int), Int.mul_left_comm _ (34:Int)] at *) <;> omega)
#print axioms facts
#print axioms Facts.budget
end Division
