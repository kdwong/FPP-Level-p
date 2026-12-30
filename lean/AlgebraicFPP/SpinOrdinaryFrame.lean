import AlgebraicFPP.SpinOrdinaryPointSigns
import AlgebraicFPP.SpinOrdinaryCoordinates

/-! Compact spin coordinates over the given parabolic. The lift of each simultaneous sign
is a condition on the subgroup alone, independent of the inducing representation. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "r₀" => N.parabolicData.compact.coordinate
variable {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A}
  {allowed : CompactType A → Prop}

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra


inductive OrdinarySpinFrame (N : NormalizedData P.pairCoordinates M) 
    (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (d : ℕ) (I : Finset (Fin c)) (ζ : Dual ℂ (ℂ ⊗[ℝ] g₀)) (μ : CompactType A) :
    (CompactType A → Prop) → Prop where
  | mk {V : Type} [AddCommGroup V] [Module ℂ V] (c₀ : RationalRepresentation A V)
      {F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] Module.End ℂ (standardSpace (Fin (c+d)))}
      {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] Module.End ℂ (standardSpace (Fin c))}
      {ε δ : ℂ} (hε : ε * ε = 1) (hδ : δ * δ = 1) (Ω : SpinPairMap (c+d) c K)
      (q : IntertwiningMap ((adjointAt κ P.pairCoordinates).dual.comp Ω.p)
        (Ω.large.tprod Ω.small))
      (r : Representation.Equiv ((typeAt κ μ).dual.comp Ω.p) ((Ω.first F ε).tprod (Ω.second G δ)))
      (t : Representation.Equiv ((Representation.dual ((pointRepresentation c₀).comp κ)).comp Ω.p)
        ((Ω.first F (-ε)).tprod (Ω.small.tprod (Ω.second G δ))))
      (hL : ∀ s, ∃ b : B →ₐ[ℂ] ℂ,
        (κ (Ω.p (Ω.lift (firstAxes c d) s))⁻¹).ofConv =
          b.comp N.parabolicData.compact.coordinate.toAlgHom)
      (hz : q ζ = ∑ i ∈ I, Pi.basisFun ℂ (Fin (c+d)) (firstAxes c d i) ⊗ₜ[ℂ]
        Pi.basisFun ℂ (Fin c) i) :
      OrdinarySpinFrame N κ d I ζ μ (fun ν ↦ ν.Occurs c₀)

theorem OrdinarySpinFrame.inducing_rows
    (hP : P.AdjointDefinedOverReal)
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hc : ∀ t : ℂ, ((χ t).value : B) = 1)
    (ζ : Module.Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hχ : ∀ (t : ℂ) (x : p), (χ t).differential x - (χ 0).differential x = t * ζ x.val)
    (hZ : finrank ℂ Z.V = 1)
    (ho : Occurs (typeAt κ μ) (compactAt κ (ordinaryRay N Z χ origin)))
    (R : OrdinarySpinFrame N κ d I ζ μ allowed) :
    OrdinarySpinRows N Z κ d I ζ μ allowed := by
  cases R with
  | mk c₀ hε hδ Ω q r t hL hz =>
    obtain ⟨η,hη⟩ := ordinary_point_signs (Ω := Ω) N Z κ hP hκ hspan hinter χ hc ζ hr hk hχ hZ ho r hL
    exact .mk c₀ hε hδ Ω q r t η hη hz

end ClassicalFPP.SectionSeven
