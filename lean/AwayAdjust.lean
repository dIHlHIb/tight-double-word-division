import AwayProduct
namespace Division.Away
open Binary
set_option maxHeartbeats 750000
variable {N T G U O x a C B v h l pi d δ : Int}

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
    (rd : near N (a-l) = d) (rδ : near N (pi+d) = δ) : Correction G U a l pi d δ := by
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
    rw [fix s.n w] at rδ
    rw [show δ-pi-d=0 by omega,show mag 0=0 by rfl]; omega

theorem fiveHalves (s : Scale N T G U O) (b : 2*mag x ≤ 5*U) :
    2*mag (near N x) ≤ 5*U := by
  have z := s.sizes
  have w : Word N (5*U/2) := by
    obtain ⟨k,hk⟩ := s.du
    exact ⟨4*G,p4 s.pg,by
      refine ⟨5*k,?_⟩
      rw [Int.mul_left_comm (4*G),Int.mul_assoc 4]
      rw [Int.mul_assoc 8] at hk; omega,
      by rw [scale_mul 4 s.gu]; unfold mag; omega⟩
  rw [mag_near s.n]
  have := near_le s.n w (show mag x ≤ 5*U/2 by omega); omega

structure Adjust (G U O x a C B v h l pi d δ : Int) : Prop where
  pi_eq : pi=x-h
  corr : Correction G U a l pi d δ
  total : mag (h+l-C-B)+costs a l pi d δ ≤ 4*G
  close : mag (C+v-x) ≤ 2*U → mag δ ≤ 3*U
  same : C=x → mag v ≤ U → mag δ ≤ 2*U
  edge : mag (C+v-x) ≤ 2*U → x=O → 0 ≤ a →
    2*(mag (h+l-C-B)+costs a l pi d δ) ≤ 7*G ∨ 2*mag δ ≤ 5*U

theorem adjust (s : Scale N T G U O) (n : 16 ≤ N)
    (p : ProductData N G U O x C B v h l)
    (ba : mag a ≤ U) (gx : 2*U ∣ x)
    (rp : near N (x-h) = pi) (rd : near N (a-l) = d) (rδ : near N (pi+d) = δ) :
    Adjust G U O x a C B v h l pi d δ := by
  have z := s.large n
  have b := rng ba; have q := rng p.rough; have m := rng p.low
  have wp : Word N (x-h) := ⟨_,s.pu,Int.dvd_sub (base gx) p.grid,
    by rw [s.uo]; unfold mag; omega⟩
  rw [fix s.n wp] at rp
  have gp : U ∣ pi := rp ▸ Int.dvd_sub (base gx) p.grid
  have bp : mag pi ≤ 3*U := by
    by_cases k : 3*U < mag pi
    · have := Int.le_of_dvd (show 0 < mag pi-3*U by omega)
        (Int.dvd_sub (absD gp) (times U 3))
      unfold mag at *; omega
    omega
  have c := correct s p ba rp.symm gp rd rδ
  have t := c.e; have f := c.f
  have u := rng c.bd; have bb := rng bp
  have w : Word N U := ⟨_,s.pg,base s.du,by rw [s.gu]; unfold mag; omega⟩
  have pf := p.fine
  have small (cl : mag (h+l-x) ≤ 2*U) (k : pi ≤ -2*U ∨ 2*U ≤ pi) :
      2*costs a l pi d δ ≤ 5*G := by
    by_cases d' : mag d ≤ U
    · exact c.small d'
    have cl' := rng cl
    have dd := bounds d
    have lim : mag (pi+d) ≤ 2*U := by
      rcases k with k|k
      · have t' := le_near s.n w.neg (show -U ≤ a-l by omega)
        rw [rd] at t'; unfold mag; omega
      have t' := near_le s.n w (show a-l ≤ U by omega)
      rw [rd] at t'; unfold mag; omega
    have := c.tight lim; unfold costs; omega
  have close {i : Int} (gi : U ∣ i) (ui : i ≤ 2*U) (cl : mag (h+l-x) ≤ i) :
      mag (pi+d) ≤ i+U := by
    have := rng cl
    rw [←rd]
    exact keep s gp (Int.dvd_add gi (Int.dvd_refl _)) (by omega) (by omega) (by unfold mag; omega)
  refine ⟨rp.symm,c,?_,?_,?_,?_⟩
  · by_cases big : G < mag (h+l-C-B)
    · obtain ⟨j,k⟩ := p.extra big
      have wh := rounded s.n (h+l); rw [p.normalized] at wh
      have gh := wh.grid s.n s.pu.twice (by rw [scale_mul 2 s.uo]; unfold mag; omega)
      have g : 2*U ∣ pi := rp ▸ Int.dvd_sub gx gh
      by_cases u' : pi ≤ -2*U ∨ 2*U ≤ pi
      · have := small (by unfold mag at j ⊢; omega) u'; omega
      have := Binary.small g (by omega) (by omega)
      have := c.tight (by unfold mag; omega)
      unfold costs; omega
    unfold costs; omega
  · intro k
    have d' := close (times U 2) (Int.le_refl _) (p.close k)
    have ww : Word N (3*U) := ⟨_,p4 s.pg,dm (dc (by decide : (4:Int) ∣ 8) s.du) 3,
      by rw [scale_mul 4 s.gu]; unfold mag; omega⟩
    rw [←rδ,mag_near s.n]; exact near_le s.n ww (by omega)
  · intro eq v'
    have d' := close (Int.dvd_refl _) (by omega) (p.exactC eq v')
    rw [←rδ]
    exact (bound s.n s.pg.twice (scale_mul 2 s.gu) (by omega : mag (pi+d) ≤ 2*U)).2
  intro k eq ap
  have cl := p.close k; have cl' := rng cl
  have eb : -2*U ≤ pi := by
    have wo : Word N (O+2*U) := ⟨_,s.pu.twice,
      Int.dvd_add (dc (by decide : (2:Int) ∣ 8) s.do') (Int.dvd_refl _),
      by rw [scale_mul 2 s.uo]; unfold mag; omega⟩
    have := near_le s.n wo (show h+l ≤ O+2*U by omega)
    rw [p.normalized] at this; omega
  by_cases nonpos : pi ≤ 0
  · have cap := le_near s.n w.neg (show -U ≤ a-l by omega)
    rw [rd] at cap
    by_cases se : -2*U < pi
    · have pz := Binary.small (Int.dvd_add gp (Int.dvd_refl _))
      by_cases zero : pi=0
      · have := c.tight (by unfold mag; omega); left; unfold costs; omega
      have := c.tight (by have := pz (by omega) (by omega); unfold mag; omega)
      left; unfold costs; omega
    have cap' := le_near s.n (Word.zero s.n) (show 0 ≤ a-l by omega)
    rw [rd] at cap'
    have := c.tight (by unfold mag; omega)
    left; unfold costs; omega
  by_cases high : 2*U ≤ pi
  · have := small cl (.inr high)
    have : mag (h+l-C-B) ≤ G := by
      by_cases b : G < mag (h+l-C-B)
      · have := (p.extra b).2; omega
      omega
    left; omega
  have pi1 := Binary.small (Int.dvd_sub gp (Int.dvd_refl _)) (by omega) (by omega)
  have lb := low s.n s.pu s.uo p.normalized (by unfold mag; omega)
  have a1 := bounds l
  have au : 2*mag (a-l) ≤ 3*U := by unfold mag; omega
  have word : Word N (3*U/2) := by
    obtain ⟨j,hj⟩ := dc (by decide : (4:Int) ∣ 8) s.du
    exact ⟨_,s.pg.twice,by
      refine ⟨3*j,?_⟩
      rw [Int.mul_left_comm (2*G),Int.mul_assoc 2]
      rw [Int.mul_assoc 4] at hj; omega,
      by rw [scale_mul 2 s.gu]; unfold mag; omega⟩
  have t' := near_le s.n word (show mag (a-l) ≤ 3*U/2 by omega)
  rw [← mag_near s.n,rd] at t'
  have := bounds d
  right; rw [←rδ]; apply fiveHalves s; unfold mag; omega
#print axioms adjust
end Division.Away
