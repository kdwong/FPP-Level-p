import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndSignature
import AlgebraicFPP.PlaneEndRetention
import AlgebraicFPP.PlaneAngularBottom

/-! The short-end comparison from the lowest weights of the coarser Levi. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneEnd
open PlaneInduction CompactPlane SpinClifford
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D


variable {I : Type} [Fintype I] {X Y V : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    {u : V} {r : ℕ} {l : Fin r → ℕ} {j : Fin r}
    (C : EvenRow (increment l j) u) (e : PairedAxes r I)
    (f : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
    {θ x : ℂ} {b : ℕ}
    (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
    (H : F₀.parabolicData.parabolic)
    {J₁ : Representations.{0} A₀} (R₁ : (F₀.parameterFunctor χ hb).obj D ⟶ J₁)
    (A₁ : AlgebraicGroupLieAlgebra ℂ A) (B₁ : I → I → AlgebraicGroupLieAlgebra ℂ A)
    (c : TauCeti.Comodule ℂ A Y)

local notation "A₂" => A₀.inclusion A₁
local notation "B₂" => fun i j ↦ A₀.inclusion (B₁ i j)
local notation "δ" => fun t ↦ rowAction c (tangentFunctional A t)

open OrdinaryGrading Axes
variable {G J : Type} [LieRing G] [LieAlgebra ℂ G] [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} (φ : G ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra Q)
    (j₀ : g →ₗ⁅ℂ⁆ G) (T₀ : G) (R : PairedLines (Fin r × Bool) J) (odd : I ↪ J)
local notation "emb" => ((skewAdjointMatricesLieSubalgebra Q).incl.comp φ.toLieHom).comp j₀

open PlaneRotation
variable {ι : Type} [Fintype ι] (w : ι → Fin r)
    (𝔞 : Submodule ℂ g) (𝔰 : Submodule ℂ m) [FiniteDimensional ℂ X]
local notation "r₀" => fun n ↦ F₀.parabolicData.ambientPair.inclusion (T n)
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))

theorem end_comparison {y : Fin r → ℝ} (i : Fin r)
    (hs : Q.transpose = Q) (hq : Q * Q = 1) (hi : Function.Injective j₀)
    (hcent : ∀ X, (∃ Y, j₀ Y = X) ↔ ⁅T₀,X⁆ = 0)
    (hy : ∀ k, y k = 0 ↔ k = i)
    (hT : (φ T₀).val = ∑ k, (y k:ℂ) • R.block k)
    (hH : (φ (j₀ H.val)).val = R.block i)
    (hrank : Fintype.card J + 1 = 4*r + 2*b) (hodd : Fintype.card I + 1 = 2*r + 2*b)
    (he : ∀ k, odd (e k) = R.v k)
    (hdis : ∀ k t, R.u k ≠ odd t)
    (hE : (φ (j₀ (A₂))).val = skewUnit (R.u (i,true)) (R.u (i,false)))
    (hK : ∀ a ∈ endAxes e i, ∀ t ∈ endAxes e i, a ≠ t →
      (φ (j₀ ((B₂) a t))).val = skewUnit (odd t) (odd a))
    (hθ : θ * θ = -1) (hl : ∀ i, 2 ≤ l i) (hu : l i ≤ 2*b+1)
    (hx : x ≠ (l i:ℂ)/2)
    (hf : Function.Surjective (TensorProduct.lift f))
    (h : RotationLaw C e f F θ
      (fun n ↦ (δ) (F₀.parabolicData.compact.tangent (T n))))
    (hc : ∀ w, ∀ v ∈ C.space w, Row F (endAxes e i) ((δ) A₁) (fun a t ↦ (δ) (B₁ a t))
      θ ((w i:ℂ)/2) (f v))
    (hS : Strings l (fun n ↦ D.action (L₀.inclusion (T n))))
    (hF : F₀.MeetsCompact)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*x) (hχ' : (χ.value:B) = 1)
    (hI : D.IsIrreducible)
    (hsup : WeightSpan l j (fun n ↦ (δ) (F₀.parabolicData.compact.tangent (T n))))
    (hsplit : SeparatePlanes L₀ 𝔰 (fun n ↦ L₀.inclusion (T (w n))))
    (hC : Compatible F₀ (T ∘ w) 𝔞 𝔰) (hm : ∀ n, (r₀) (w n) ∈ 𝔞)
    (hc₁ : ∀ Z ∈ 𝔞, ⁅Z,(A₂)⁆ = 0)
    (hc₂ : ∀ Z ∈ 𝔞, ∀ s ∈ endAxes e i, ∀ t ∈ endAxes e i, s ≠ t → ⁅Z,(B₂) s t⁆ = 0)
    (hmin : ∀ (a : ℤˣ) (q : ℝ) (z : ι → ℤ), LeastSpin (T₁) w i b q z →
      ∀ p : X →ₗ[ℂ] (J₀).V, Row F (endAxes e i) ((J₀).action (A₂))
        (actionK (J₀).action (B₂)) (a.val*θ) (q:ℂ) p →
        (∀ n s, (J₀).action ((r₀) (w n)) (p s) = (z n:ℂ) • p s) →
        (∀ s, linearMap R₁ (p s) = 0) → p = 0) :
    Detects c R₁ := by
  apply on_bottom F₀ hb χ D T R₁ w 𝔞 𝔰 c hF hχ' hl hS hsup hsplit hC hm
  intro ht
  refine detects_orthogonal F₀ hb χ D C e f T H R₁ A₁ B₁ c φ j₀ T₀ R odd i hs hq hi
    hcent hy hT hH hrank hodd he hdis hE hK hθ hl hu hx hf h hc hS hF hr hD hχ hχ' ?_
  intro a
  have hli := hl i
  exact retain_end F₀ hb χ D T R₁ w 𝔞 𝔰 ht hI hF hχ' hS (by omega) hc₁ hc₂ (hmin a)

#print axioms end_comparison
end PlaneEnd
end ClassicalFPP.SectionSeven
