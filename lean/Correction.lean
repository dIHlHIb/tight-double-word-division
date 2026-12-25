import Connect
open Binary
namespace Division
set_option linter.unusedVariables false
variable {N T G U O x a C B v h l pi d δ : Int}

def costs (a l pi d δ : Int) := mag (d-a+l) + mag (δ-pi-d)

structure Correction (G U a l pi d δ : Int) : Prop where
  e : mag (d-a+l) ≤ G
  f : mag (δ-pi-d) ≤ 2*G
  bd : mag d ≤ 2*U
  bj : mag (pi+d) ≤ 4*U
  bδ : mag δ ≤ 4*U
  tight : mag (pi+d) ≤ 2*U → mag (δ-pi-d) ≤ G
  small : mag d ≤ U → 2*costs a l pi d δ ≤ 5*G

theorem correct (s : Scale N T G U O) (p : ProductData N G U O x C B v h l)
    (ba : mag a ≤ U) (xp : pi = x-h) (gp : U ∣ pi)
    (rd : rn N (a-l) = d) (rδ : rn N (pi+d) = δ) : Correction G U a l pi d δ := by
  have z := s.sizes
  have b := rng ba
  have c := rng p.low
  have i := bound s.n s.pg.twice (scale_mul 2 s.gu) (x:=a-l) (by unfold mag; omega)
  rw [rd] at i
  have e : mag (d-a+l) ≤ G := by have := bounds (a-l-d); unfold mag; omega
  have j : mag (pi+d) ≤ 4*U := by
    have := rng p.rough; have := rng e; unfold mag; omega
  have k := bound s.n (p4 s.pg) (scale_mul 4 s.gu) j
  rw [rδ] at k
  have f : mag (δ-pi-d) ≤ 2*G := by have := bounds (pi+d-δ); unfold mag; omega
  refine ⟨e,f,i.2,j,k.2,?_,?_⟩
  · intro y
    have t := (bound s.n s.pg.twice (scale_mul 2 s.gu) y).1
    rw [rδ] at t; have := bounds (pi+d-δ); unfold mag; omega
  · intro u
    unfold costs
    by_cases q : mag d < U
    · have t := low s.n s.pg s.gu (x:=d) (t:=a-l-d)
        (by rw [show d+(a-l-d)=a-l by omega,rd]) q
      have := bounds (a-l-d); have := bounds (d-a+l); omega
    have gd : U ∣ d := ofAbsD (by rw [show mag d = U by omega]; exact Int.dvd_refl _)
    have w : Word N (pi+d) := ⟨_,s.pu,Int.dvd_add gp gd,by rw [s.uo]; omega⟩
    rw [w.fix s.n] at rδ
    rw [show δ-pi-d=0 by omega,show mag 0=0 by rfl]; omega

theorem dependent (s : Scale N T G U O) (p : ProductData N G U O x C B v h l)
    (wa : Word N a) (ba : mag a ≤ U) (gp : U ∣ pi)
    (rd : rn N (a-l) = d) (rδ : rn N (pi+d) = δ)
    (c : Correction G U a l pi d δ) (ab : U < 2*mag a) (bb : U < 2*mag B) :
    costs a l pi d δ ≤ 2*G := by
  have z := s.sizes
  have ga := wa.grid s.n s.pg (by rw [s.gu]; omega)
  have g := Int.dvd_sub ga (p.coarse bb)
  have exactE (w : Word N (a-l)) : costs a l pi d δ ≤ 2*G := by
    rw [w.fix s.n] at rd
    unfold costs
    rw [show d-a+l=0 by omega,show mag 0=0 by rfl]
    have := c.f; omega
  by_cases t : mag (a-l) ≤ U
  · exact exactE ⟨_,s.pg,g,by rw [s.gu]; omega⟩
  have i := rng p.low; have j := rng ba
  have m : mag (a-l) ≤ 2*U := by unfold mag; omega
  by_cases u : mag (a-l) = 2*U
  · exact exactE ⟨_,s.pg.twice,ofAbsD (by rw [u]; exact dm (dc (by decide : (2:Int) ∣ 8) s.du) 2),
      by rw [scale_mul 2 s.gu]; omega⟩
  have b := in_binade s.n s.pg.twice (x:=a-l) (by rw [scale_mul 2 s.gu]; omega)
    (by rw [scale_mul 2 s.gu]; omega)
  rw [rd] at b
  cases b.2 with
  | inl f =>
    have := bounds (a-l-d)
    have h' := Binary.small (Int.dvd_sub g (base b.1)) (by omega) (by omega)
    unfold costs; rw [show d-a+l=0 by omega,show mag 0=0 by rfl]
    have := c.f; omega
  | inr f =>
    have g' := f.2
    rw [show 2*(2*G)=4*G by omega] at g'
    have b' := c.bj
    have w : Word N (pi+d) :=
      ⟨_,p4 s.pg,Int.dvd_add (Int.dvd_trans (dc (by decide : (4:Int) ∣ 8) s.du) gp) g',
        by rw [scale_mul 4 s.gu]; omega⟩
    rw [w.fix s.n] at rδ
    unfold costs; rw [show δ-pi-d=0 by omega,show mag 0=0 by rfl]
    have := c.e; omega

theorem exceptional (s : Scale N T G U O) (p : ProductData N G U O x C B v h l)
    (xl : O < x) (dx : 2*U ∣ x) (xp : pi = x-h) (gp : U ∣ pi)
    (bp : mag pi ≤ 3*U) (c : Correction G U a l pi d δ) (u : mag (pi+d) ≤ 3*U) :
    2*costs a l pi d δ ≤ 5*G := by
  have z := s.sizes
  by_cases j : mag (pi+d) ≤ 2*U
  · have := c.tight j; have := c.e; unfold costs; omega
  by_cases k : mag d ≤ U
  · exact c.small k
  have db := c.bd; have dd := bounds d
  have b := bounds pi; have i := bounds (pi+d)
  have lp := Int.le_of_dvd (show 0 < mag pi by omega) (absD gp)
  have eq : mag pi = U := by
    by_cases f : mag pi = U
    · exact f
    have a' := Int.le_of_dvd (show 0 < mag pi-U by omega) (Int.dvd_sub (absD gp) (Int.dvd_refl U))
    have t := Binary.small (Int.dvd_sub (absD gp) (times U 2)) (by omega) (by omega)
    omega
  have l' := Int.le_of_dvd (show 0 < x-O by omega)
    (Int.dvd_sub dx (dc (by decide : (2:Int) ∣ 8) s.do'))
  have wh := rounded s.n (h+l)
  rw [p.normalized] at wh
  have gh := wh.grid s.n s.pu.twice (by rw [scale_mul 2 s.uo]; unfold mag; omega)
  have := Binary.small (Int.dvd_sub dx gh) (by omega) (by omega)
  omega
#print axioms dependent
#print axioms exceptional
end Division
