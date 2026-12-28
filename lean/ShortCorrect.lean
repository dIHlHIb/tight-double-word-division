import ShortProduct
namespace Division.Short
open Binary
set_option maxHeartbeats 650000
variable {N T G U O X C v c₀ r h l a pi d δ : Int}

structure Local (G U a l pi d δ : Int) : Prop where
  e : mag (d-a+l) ≤ G
  f : mag (δ-pi-d) ≤ 2*G
  bj : mag (pi+d) ≤ 4*U
  bδ : mag δ ≤ 4*U
  small : mag (a-l) ≤ U → 2*costs a l pi d δ ≤ 5*G

theorem joint (s : Scale N T G U O) (p : Product N G U O X C v c₀ r h l)
    (wa : Word N a) (ba : mag a ≤ U) (gp : U ∣ pi)
    (rd : rn N (a-l) = d) (rδ : rn N (pi+d) = δ)
    (c : Local G U a l pi d δ) (ab : U ≤ 2*mag a) (bb : U ≤ mag r) :
    costs a l pi d δ ≤ 2*G := by
  have z := s.sizes
  have ga := wa.grid s.n s.pg (by rw [s.gu]; omega)
  have gr := p.wr.grid s.n s.pg (by rw [s.gu]; omega)
  have gl : G ∣ l := by
    rw [show l=c₀+r-h by have := p.sum; omega]
    exact Int.dvd_sub (Int.dvd_add (Int.dvd_trans (base s.du) p.gc) gr) (Int.dvd_trans (base s.du) p.gh)
  have g := Int.dvd_sub ga gl
  have exactE (w : Word N (a-l)) : costs a l pi d δ ≤ 2*G := by
    rw [w.fix s.n] at rd
    unfold costs
    rw [show d-a+l=0 by omega,show mag 0=0 by rfl]
    have := c.f; omega
  by_cases t : mag (a-l) ≤ U
  · exact exactE ⟨_,s.pg,g,by rw [s.gu]; omega⟩
  have i := rng p.small; have j := rng ba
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

structure Adjust (G U X C v r h l a pi d δ : Int) : Prop where
  exactPi : pi=X-h
  size : mag δ ≤ 4*U
  close : mag (C+v-X) ≤ 2*U → mag δ ≤ 3*U
  total : costs a l pi d δ ≤ 3*G
  paired : U ≤ 2*mag a → U ≤ mag r → costs a l pi d δ ≤ 2*G
  small : mag (a-l) ≤ U → 2*costs a l pi d δ ≤ 5*G

theorem adjust (s : Scale N T G U O)
    (p : Product N G U O X C v c₀ r h l) (gx : 2*U ∣ X)
    (wa : Word N a) (ba : mag a ≤ U)
    (rp : rn N (X-h) = pi)
    (rd : rn N (a-l) = d) (rδ : rn N (pi+d) = δ) :
    Adjust G U X C v r h l a pi d δ := by
  have z := s.sizes
  have ll := rng p.small
  have ab := rng ba
  have qq := rng p.far
  have w : Word N (X-h) := ⟨U,s.pu,Int.dvd_sub (base gx) p.gh,by rw [s.uo]; unfold mag; omega⟩
  rw [w.fix s.n] at rp
  have gp : U ∣ pi := rp ▸ Int.dvd_sub (base gx) p.gh
  have bm : mag pi ≤ 4*U := by unfold mag; omega
  have e : mag (d-a+l) ≤ G := by
    have m := (bound s.n s.pg.twice (scale_mul 2 s.gu) (x:=a-l) (by unfold mag; omega)).1
    rw [rd] at m; have := bounds (a-l-d); unfold mag; omega
  have bj : mag (pi+d) ≤ 4*U := by
    rw [← rd]; exact keep s gp (times U 4) bm (by omega) (by unfold mag; omega)
  have f := bound s.n (p4 s.pg) (scale_mul 4 s.gu) bj
  rw [rδ] at f
  have c : Local G U a l pi d δ := by
    refine ⟨e,by have := bounds (pi+d-δ); unfold mag; omega,bj,f.2,?_⟩
    intro b
    have m := (bound s.n s.pg s.gu b).1
    rw [rd] at m
    unfold costs; have := bounds (pi+d-δ); have := bounds (a-l-d); unfold mag; omega
  refine ⟨rp.symm,c.bδ,?_,by unfold costs; have := c.f; omega,joint s p wa ba gp rd rδ c,c.small⟩
  intro j
  have t := rng (p.close j)
  have k : mag (pi+d) ≤ 3*U := by
    rw [←rd]; exact keep s gp (times U 3) bm (by omega) (by unfold mag; omega)
  have ww : Word N (3*U) := ⟨_,p4 s.pg,dm (dc (by decide : (4:Int) ∣ 8) s.du) 3,
    by rw [scale_mul 4 s.gu]; unfold mag; omega⟩
  rw [←rδ,mag_rn s.n]
  exact rn_le s.n ww k
#print axioms adjust
end Division.Short
