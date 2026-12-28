import ShortSpec
import Estimate
namespace Division.Short
open Binary
set_option maxHeartbeats 750000
variable {N T G U O X C B v c r h l a pi d δ : Int}

-- Moving the sum by rounding its last term cannot leave a word interval.
theorem keep (s : Scale N T G U O) {m e : Int} (gm : U ∣ m) (ge : U ∣ e)
    (bm : mag m ≤ 4*U) (be : e ≤ 4*U) (b : mag (m+v) ≤ e) :
    mag (m+rn N v) ≤ e := by
  have z := s.sizes
  have w : Word N (e-m) :=
    ⟨_,s.pu,Int.dvd_sub ge gm,by rw [s.uo]; have := bounds m; have := bounds (m+v); unfold mag; omega⟩
  have w' : Word N (-e-m) :=
    ⟨_,s.pu,Int.dvd_sub (Int.dvd_neg.mpr ge) gm,by rw [s.uo]; have := bounds m; have := bounds (m+v); unfold mag; omega⟩
  have := rng b
  have := rn_le s.n w (show v ≤ e-m by omega)
  have := le_rn s.n w' (show -e-m ≤ v by omega)
  unfold mag; omega

structure Product (N G U O X C v c r h l : Int) : Prop where
  sum : h+l=c+r
  small : mag l ≤ U
  gh : U ∣ h
  gc : U ∣ c
  wr : Word N r
  far : mag (h+l-X) ≤ 3*U
  close : mag (C+v-X) ≤ 2*U → mag (h+l-X) ≤ 2*U
  err : mag (C+v-h-l) ≤ 2*G
  mid : mag (C-c+v) ≤ 2*U → mag (C+v-h-l) ≤ G
  mid' : mag r < 2*U → mag (C+v-h-l) ≤ G
  tiny : mag r < U → 2*mag (C+v-h-l) ≤ G
  thin : O+4*U ≤ X → 2*X ≤ 3*O → 2*mag v ≤ 3*U → 2*U ≤ mag r → 2*mag l ≤ U
  e : mag (C-c) ≤ U

theorem mkProduct (s : Scale N T G U O) (n : 16 ≤ N)
    (xl : O ≤ X) (xu : X ≤ 2*O-2*U) (gx : 2*U ∣ X)
    (cu : C < 2*O) (cx : mag (C-X) ≤ 2*U) (bv : mag v ≤ 2*U)
    (cv : mag (C+v-X) ≤ 3*U)
    (rc : rn N C = c) (rr : rn N (C-c+v) = r) (hl : fast N c r = (h,l)) :
    Product N G U O X C v c r h l := by
  have z := s.large n
  have xc := rng cx
  have e : mag (C-c) ≤ U := by
    have b := (bound s.n s.pu.twice (scale_mul 2 s.uo) (x:=C) (by unfold mag; omega)).1
    rw [rc] at b; omega
  have ec := rng e; have vc := rng bv
  have wc := rounded s.n C; rw [rc] at wc
  have gc := wc.grid s.n s.pu (by rw [s.uo]; unfold mag; omega)
  have wr := rounded s.n (C-c+v); rw [rr] at wr
  have b := bound s.n (p4 s.pg) (scale_mul 4 s.gu) (x:=C-c+v) (by unfold mag; omega)
  rw [rr] at b
  have sum := fast_sum s.n wc wr (by have := bounds c; omega)
  rw [hl] at sum; dsimp only at sum
  have rh : rn N (h+l)=h := by rw [sum]; exact congrArg Prod.fst hl
  have lim {k : Int} (g : U ∣ k) (u : k ≤ 4*U) (b : mag (C+v-X) ≤ k) :
      mag (h+l-X) ≤ k := by
    rw [sum,show c+r-X=c-X+r by omega,←rr]
    apply keep s (Int.dvd_sub gc (base gx)) g (by unfold mag; omega) u
    rw [show c-X+(C-c+v)=C+v-X by omega]; exact b
  have far := lim (times U 3) (by omega) cv
  have q := rng far
  have near : mag (h+l-h) ≤ U ∧ h ≤ 2*O := by
    by_cases j : h+l ≤ 2*O
    · have m := bound s.n s.pu.twice (scale_mul 2 s.uo) (x:=h+l) (by unfold mag; omega)
      rw [rh] at m; have := bounds h; omega
    have a := bin s.n (p4 s.pu) (scale_mul 4 s.uo) (x:=h+l)
      (by omega) (by omega) (dm (dc (by decide : (4:Int) ∣ 8) s.do') 2) (.inl (by omega))
    rw [rh] at a; unfold mag; omega
  rw [show h+l-h=l by omega] at near
  have ll := rng near.1
  have wh := rounded s.n (h+l); rw [rh] at wh
  have gh := wh.grid s.n s.pu (by rw [s.uo]; unfold mag; omega)
  have eq : C+v-h-l=C-c+v-r := by omega
  refine ⟨sum,near.1,gh,gc,wr,far,lim (times U 2) (by omega),
    by rw [eq]; omega,?_,?_,?_,?_,e⟩
  · intro m
    have t := (bound s.n s.pg.twice (scale_mul 2 s.gu) m).1
    rw [rr] at t; rw [eq]; omega
  · intro m
    have t := low s.n s.pg.twice (scale_mul 2 s.gu) (t:=C-c+v-r)
      (by rw [show r+(C-c+v-r)=C-c+v by omega,rr]) m
    rw [eq]; omega
  · intro m
    rw [eq]
    exact low s.n s.pg s.gu (by rw [show r+(C-c+v-r)=C-c+v by omega,rr]) m
  · intro x4 xm vm rm
    have ww : Word N (5*U/2) := by
      have m := dc (by decide : (8:Int) ∣ 8) s.du
      obtain ⟨k,hk⟩ := m
      exact ⟨4*G,p4 s.pg,by
        refine ⟨5*k,?_⟩
        rw [Int.mul_left_comm (4*G),Int.mul_assoc 4]
        rw [Int.mul_assoc 8] at hk; omega,
        by rw [scale_mul 4 s.gu]; unfold mag; omega⟩
    have rb := rn_le s.n ww (show mag (C-c+v) ≤ 5*U/2 by unfold mag at vm ⊢; omega)
    rw [←mag_rn s.n,rr] at rb
    have gc' : 2*U ∣ c := by
      exact wc.grid s.n s.pu.twice (by rw [scale_mul 2 s.uo]; unfold mag; omega)
    have w {m : Int} (g : 2*U ∣ m) (l : O-6*U ≤ m) (u : m ≤ 2*O) : Word N m :=
      ⟨_,s.pu.twice,g,by rw [scale_mul 2 s.uo]; unfold mag; omega⟩
    have rs := bounds r
    by_cases r0 : 0 ≤ r
    · have t := nearest s.n (w (Int.dvd_add gc' (Int.dvd_refl _)) (by omega) (by omega)) (h+l)
      rw [rh] at t; unfold mag at t ⊢; omega
    have t := nearest s.n (w (Int.dvd_sub gc' (Int.dvd_refl _)) (by omega) (by omega)) (h+l)
    rw [rh] at t; unfold mag at t ⊢; omega
#print axioms mkProduct
end Division.Short
