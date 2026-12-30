import ClassicalFPP.SectionEightAreaMorphisms
import ClassicalFPP.SectionEightComplementary
import ClassicalFPP.SectionEightImage

/-! The pairing between opposite principal series on the area forms and
the induced Hermitian form on the simple quotient. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionEight
open Signed PlaneOperators SectionNine
set_option autoImplicit false
set_option maxHeartbeats 710000
universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {M N J : HC.{u} P} {τ : Representation ℂ K W}
  {n b : ℕ} {c a s : ℝ} {ξ : Fin (n+1) → ℝ}
local notation "I" => Fin (n+1)

variable (B : N.obj.V →ₗ⋆[ℂ] M.obj.V →ₗ[ℂ] ℂ)
  (U : Fin (n+1) → τ.IntertwiningMap M.obj.compactAction)
  (V : Fin (n+1) → τ.IntertwiningMap N.obj.compactAction) (e : Fin b → W)

private theorem area_expansion (y z : I → ℝ) (v : W) :
    (B (areaMap V y v) (areaMap U z v)).re =
      ∑ i, ∑ j, y i * z j * (B (V i v) (U j v)).re := by
  simp only [areaMap_apply,map_sum,LinearMap.sum_apply,map_smulₛₗ,Complex.conj_ofReal,
    LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,Complex.re_sum,Finset.mul_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Orthogonality of the individual compact maps determines the entire trace pairing. -/
theorem area_trace (orth : ∀ i j, (∑ k, (B (V i (e k)) (U j (e k))).re) =
    if i = j then s else 0) (y z : I → ℝ) :
    (∑ k, (B (areaMap V y (e k)) (areaMap U z (e k))).re) = s * euclidean n y z := by
  simp_rw [area_expansion B U V]
  rw [Finset.sum_comm,euclidean_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,orth]
  simp [mul_ite,mul_comm s]

variable {U V}

/-- Only the factorization at the prescribed exponent and the individual
orthogonality relations are required. -/
theorem AreaFactorization.trace {w : Signed n} {p : M ⟶ N}
    (h : AreaFactorization ξ c a U w N p V) (hc : 0 ≤ c)
    (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j)
    (q : M ⟶ J) (H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ)
    (desc : ∀ v z, H (GK.linear q.hom v) (GK.linear q.hom z) = B (GK.linear p.hom v) z)
    (orth : ∀ i j, (∑ k, (B (V i (e k)) (U j (e k))).re) = if i = j then s else 0)
    (y z : I → ℝ) :
    (∑ k, (H (GK.linear q.hom (areaMap U y (e k)))
      (GK.linear q.hom (areaMap U z (e k)))).re) = s * euclidean n (product hc a w ξ y) z := by
  simp_rw [desc,h.apply hc hξ hn]
  exact area_trace B U V e orth _ _

/-- Negativity on the actual compact isotypic subspace. Neither injectivity
of the compact maps nor invertibility of the full product is required. -/
theorem AreaFactorization.negative {p : M ⟶ N} {d : ℕ} {t ε : ℝ}
    (h : AreaFactorization ξ (1/2 + d + ε*t) a U (longest n) N p V)
    (ht : |t| ≤ 1/2) (hε : ε*t = -|t|) (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j)
    {S : Set I} (hm : Moving ξ (d:ℝ) t S)
    (q : M ⟶ J) (H : J.obj.V →ₗ⋆[ℂ] J.obj.V →ₗ[ℂ] ℂ)
    (desc : ∀ v z, H (GK.linear q.hom v) (GK.linear q.hom z) = B (GK.linear p.hom v) z)
    (hs : 0 < s)
    (orth : ∀ i j, (∑ k, (B (V i (e k)) (U j (e k))).re) = if i = j then s else 0) :
    ∃ v ∈ isotypic τ J.obj.compactAction, (H v v).re < 0 := by
  have hc : 0 ≤ 1/2 + (d:ℝ) + ε*t := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let F := canonical n hc a
  exact moving_quotient q τ H ht hε F hξ hn hm (euclidean n) (euclidean_continuous n)
    euclidean_pos (F.longest_adjoint hc (canonical_end hc a)) (areaMap U) e hs
    (fun y ↦ h.trace B e hc hξ hn q H desc orth y y)

end ClassicalFPP.SectionEight
