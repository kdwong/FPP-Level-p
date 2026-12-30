import ClassicalFPP.SectionEightRetainedCartanFactor
import ClassicalFPP.PairedRealSpan
import AlgebraicFPP.CartanFactorCharacter

/-! The real parameter of the residual factor. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Retains

variable {A g B A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) d t)
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d) (U : BottomLayerCartan D Q)
  {z : Fin d → ℝ} (T : DiagonalChamber C₁ z)

local notation "H₁" => L.compactRestriction C C₁
local notation "A₀" i:arg => C.coords.symm (Pi.single (L.index i) 1)
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "inc₀" => L.axisInclusion C C₁ U T
local notation "pr₀" => L.axisProjection C C₁ U T

/-- A real parameter restricts to a real parameter of the retained
factor with each coefficient unchanged. -/
theorem restricted_real [Nontrivial (Fin d)] (ψ : Module.Dual ℂ Q.C.h)
    (hψ : ψ ∈ Q.C.rootSystem.rootSpan ℝ) :
    ψ.comp (inc₀).toLinearMap ∈ T.ordinaryCartan.rootSystem.rootSpan ℝ := by
  apply typeD_real_mem_rootSpan T.ordinaryCartan.rootSystem T.basis T.root_range
  intro i
  refine (congrArg Complex.im (L.restrict_parameter C C₁ U T ψ i)).trans ?_
  exact typeD_real_coordinate Q.C.rootSystem (C.fullBasis U) (C.full_root_range U)
    hψ (L.index i)

variable {S : Type} [LieRing S] [LieAlgebra ℂ S]
  (e : ((ℂ ⊗[ℝ] g₁) × S) ≃ₗ⁅ℂ⁆ Q.l)
  (hc : ∀ H, (e.symm (Q.leviPair.inclusion (U.tangent H))).1 =
    (L.compactRestriction C C₁ H).val.val)
  (hz : ∀ i, (e.symm (Q.leviPair.inclusion
    (U.tangent (C.coords.symm (Pi.single (L.index i) 1))))).2 = 0)
variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

include hc hz in
/-- The normalized parameter of the first summand is obtained by
restricting the Cartan coordinates, including repeated entries. -/
theorem restricted_character [Nontrivial (Fin d)] (Z : Representations.{0} Q.leviPair)
    (ψ : Module.Dual ℂ Q.C.h) (hψ : ψ ∈ Q.C.rootSystem.rootSpan ℝ)
    (hZ : Q.HasLeviInfinitesimalCharacter Z ψ) :
    ∃ ν : T.ordinaryCartan.rootSystem.rootSpan ℝ,
      HasInfinitesimalCharacter
        (Z.action.comp (e.toLieHom.comp (LieHom.inl ℂ (ℂ ⊗[ℝ] g₁) S)))
        (T.ordinaryCartan.centralCharacter ν.val) ∧
      ∀ i, T.basis.repr ν.val i = (C.fullBasis U).repr ψ (L.index i) := by
  let F := L.cartanFactor C C₁ U T e hc hz
  exact ⟨⟨_,L.restricted_real C C₁ U T ψ hψ⟩,F.character Z ψ hZ,
    L.restrict_parameter C C₁ U T ψ⟩

end ClassicalFPP.SectionEight.Retains
