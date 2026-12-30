import AlgebraicFPP.ExteriorCartan
import AlgebraicFPP.OrthogonalUnitaryWeights
import ClassicalFPP.SectionFourUnitaryHighestDifferential

/-! Restriction of the original compact Cartan to a unitary block.
The differential of a fixed character cancels when two weights are
compared. This permits a common determinant twist on a cover. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP
open SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q}
  {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {σ : CompactType A₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
variable {a b p q : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {l : Fin p ↪o Fin a} {r : Fin q ↪o Fin b}
  {K : UnitaryCompactCoordinates A p q}

local notation "T₁" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "eval" => tangentFunctional (ℂ ⊗[ℝ] A)

/-- The top and bottom planes of a unitary block on the original
Cartan. Positive Levi directions are strictly upper triangular in
the two compact matrix factors. -/
structure UnitaryAxes (C : BottomLayerCartan D Q) (K : UnitaryCompactCoordinates A p q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b) where
  project : 𝔨 → T₁
  top : ∀ H i j, eval (project (C.tangent H)) (K.topEntry i j) =
    if i = j then e (.inl (l i)) H else 0
  bottom : ∀ H i j, eval (project (C.tangent H)) (K.bottomEntry i j) =
    if i = j then e (.inr (r i)) H else 0
  upper : ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
    (∀ i j, ¬ i < j → eval (project Y) (K.topEntry i j) = 0) ∧
    (∀ i j, ¬ i < j → eval (project Y) (K.bottomEntry i j) = 0)

namespace UnitaryAxes
variable (U : UnitaryAxes C K e l r) {w : UnitaryWeight p q}

include U in
theorem eigenvector {τ : CompactType A} (h : K.HasHighestWeight τ w) :
    ∃ x : Fin τ.dim → ℂ, x ≠ 0 ∧
      (∀ H, LinearMap.tensorComponent (eval (U.project (C.tangent H))) (τ.action.coact x) =
        orthogonalUnitaryWeight e l r w H • x) ∧
      ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
          (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
        LinearMap.tensorComponent (eval (U.project Y)) (τ.action.coact x) = 0 := by
  obtain ⟨x,hx,hd,hp⟩ := unitaryCompact_highestVector_differential K τ w h
  refine ⟨x,hx,fun H ↦ ?_,fun Y hY ↦ hp _ (U.upper Y hY).1 (U.upper Y hY).2⟩
  have he := hd (U.project (C.tangent H))
    (fun i j hij ↦ by rw [U.top, if_neg hij])
    (fun i j hij ↦ by rw [U.bottom, if_neg hij])
  simpa only [U.top, U.bottom, if_true, orthogonalUnitaryWeight, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using he

variable {ξ : Dual ℂ D.h} (S : ExteriorCartan C φ σ ξ)

/-- On the first factor, a fixed character is allowed in addition
to the differential of the ordinary unitary compact type. -/
def TwistedType (τ : CompactType A₁) (w : UnitaryWeight p q) (κ : Dual ℂ D.h) : Prop :=
  ∃ (δ : CompactType A) (_ : K.HasHighestWeight δ w)
    (f : (Fin δ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)), Function.Injective f ∧
    (∀ (H : D.h) x,
      (letI := τ.action; coactComponent (tangentFunctional _
        (pr₁ (S.lift (C.tangent H)))) (f x)) =
          f (LinearMap.tensorComponent (eval (U.project (C.tangent H))) (δ.action.coact x)) +
          κ H • f x) ∧
    ∀ Y : 𝔨, Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
      ∀ x, (letI := τ.action; coactComponent (tangentFunctional _ (pr₁ (S.lift Y))) (f x)) =
        f (LinearMap.tensorComponent (eval (U.project Y)) (δ.action.coact x))

theorem firstHighest {τ : CompactType A₁} {κ : Dual ℂ D.h} (h : U.TwistedType S τ w κ) :
    S.FirstHighest τ (orthogonalUnitaryWeight e l r w + κ) := by
  obtain ⟨δ,hδ,f,hf,hd,hp⟩ := h
  obtain ⟨x,hx,hdiag,hpos⟩ := U.eigenvector hδ
  refine ⟨f x,fun he ↦ hx (hf (he.trans (map_zero f).symm)),?_,?_⟩
  · intro H
    rw [hd, hdiag H, map_smul, LinearMap.add_apply, add_smul]
  intro Y hY
  rw [hp Y hY, hpos Y hY, map_zero]

theorem ordinary {K₁ : UnitaryCompactCoordinates A₁ p q}
    (U₁ : UnitaryAxes C K₁ e l r)
    (hU : ∀ Y, U₁.project Y = pr₁ (S.lift Y))
    {τ : CompactType A₁} (h : K₁.HasHighestWeight τ w) :
    U₁.TwistedType S τ w 0 := by
  refine ⟨τ,h,LinearMap.id,Function.injective_id,?_,?_⟩
  · intro H x
    rw [hU,LinearMap.zero_apply,zero_smul,add_zero]
    rfl
  intro Y _ x
  rw [hU]
  rfl

end UnitaryAxes
end ClassicalFPP
