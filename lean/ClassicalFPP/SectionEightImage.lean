import ClassicalFPP.SectionEightSimple
import ClassicalFPP.SectionNineImage

/-! Section 8. The sign on the residual quotient in the ABPTV category. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n
open Signed RankOneTransition
variable {x : Fin (n+1) → ℝ} {S : Set (Fin (n+1))} {δ t c : ℝ}

open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {M J : HC.{u} P}

theorem PlaneOperators.negative (F : PlaneOperators n (1/2 + δ - |t|))
    (hm : Moving x δ t S) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i) (hc : 0 ≤ 1/2 + δ - |t|)
    (b : LinearMap.BilinForm ℝ (I → ℝ))
    (hb : Continuous fun p : (I → ℝ) × (I → ℝ) ↦ b p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (hs : ∀ ξ, Antitone ξ → (∀ j, 0 ≤ ξ j) →
      ∀ v u, b (F.normalized (longest n) ξ v) u = b (F.normalized (longest n) ξ u) v) :
    ∃ v, b (F.normalized (longest n) x v) v < 0 := by
  have hz := speed_anti hm hx
  have h := (F.along hc hx hn hz).negative hm hx hc b hb hp
    (fun s h ↦ hs _ (ray_order hx hz h) (ray_nonneg hn S h))
  change ∃ v, b (F.normalized (longest n) (ray x S 0) v) v < 0 at h
  rwa [ray_zero] at h

/-- A nonempty set of moving planes gives a negative vector in the indicated
isotypic component of the actual image module. -/
theorem moving_quotient (q : M ⟶ J) (τ : Representation ℂ K W)
    (H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ)
    {d : ℕ} (ht : |t| ≤ 1/2) {ε : ℝ} (hε : ε * t = -|t|)
    (F : PlaneOperators n (1/2 + d + ε*t))
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (hm : Moving x (d : ℝ) t S)
    (b : LinearMap.BilinForm ℝ (I → ℝ))
    (hb : Continuous fun p : (I → ℝ) × (I → ℝ) ↦ b p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (hs : ∀ ξ, Antitone ξ → (∀ j, 0 ≤ ξ j) →
      ∀ v u, b (F.normalized (longest n) ξ v) u = b (F.normalized (longest n) ξ u) v)
    (reciprocity : (I → ℝ) → τ.IntertwiningMap M.obj.compactAction)
    {r : ℕ} (basis : Fin r → W) (hpos : 0 < c)
    (himage : ∀ y, (∑ j, (H (GK.linear q.hom (reciprocity y (basis j)))
        (GK.linear q.hom (reciprocity y (basis j)))).re) =
      c * b (F.normalized (longest n) x y) y) :
    ∃ v ∈ isotypic τ J.obj.compactAction, (H v v).re < 0 := by
  have hc : 0 ≤ 1/2 + (d : ℝ) - |t| := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hc' : 1/2 + (d : ℝ) + ε*t = 1/2 + d - |t| := by rw [hε, sub_eq_add_neg]
  generalize hwall : 1/2 + (d : ℝ) + ε*t = w at F hs himage
  rw [hc'] at hwall
  subst w
  obtain ⟨v,hv⟩ := F.negative hm hx hn hc b hb hp hs
  exact negative_of_trace q H (reciprocity v) basis
    ((himage v).trans_lt (mul_neg_of_pos_of_neg hpos hv))

/-- Residual negativity from the two simple differential identities, the
multiplication law, the compact reciprocity maps, and the image pairing.
The list of absolute values is sorted including multiplicities. -/
theorem residual_quotient (q : M ⟶ J) (τ : Representation ℂ K W)
    (H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ)
    {d m : ℕ} (hd : d ≤ 1) (ht : |t| ≤ 1/2) {ε : ℝ} (hε : ε * t = -|t|)
    (F : PlaneOperators n (1/2 + d + ε*t))
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (e : Fin (m + 2) ≃ I ⊕ (I ⊕ Fin d))
    (a : Fin (m + 2) → ℝ) (ha : Antitone a) (he : ∀ i, entry x d t (e i) = a i)
    (hout : (∃ i : Fin m, 1 < a i.castSucc.castSucc - a i.castSucc.succ) ∨
      1 < a (Fin.last m).castSucc + a (Fin.last (m+1)))
    (b : LinearMap.BilinForm ℝ (I → ℝ))
    (hb : Continuous fun p : (I → ℝ) × (I → ℝ) ↦ b p.1 p.2)
    (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (hs : ∀ ξ, Antitone ξ → (∀ j, 0 ≤ ξ j) →
      ∀ v u, b (F.normalized (longest n) ξ v) u = b (F.normalized (longest n) ξ u) v)
    (reciprocity : (I → ℝ) → τ.IntertwiningMap M.obj.compactAction)
    {r : ℕ} (basis : Fin r → W) (hpos : 0 < c)
    (himage : ∀ y, (∑ j, (H (GK.linear q.hom (reciprocity y (basis j)))
        (GK.linear q.hom (reciprocity y (basis j)))).re) =
      c * b (F.normalized (longest n) x y) y) :
    ∃ v ∈ isotypic τ J.obj.compactAction, (H v v).re < 0 := by
  obtain ⟨S,hm⟩ := exists_moving hn hd ht e a ha he hout
  exact moving_quotient q τ H ht hε F hx hn hm b hb hp hs reciprocity basis hpos himage

end ClassicalFPP.SectionEight
