import AlgebraicFPP.SpinPointScalars
import AlgebraicFPP.SpinOrdinaryEvaluation
import AlgebraicFPP.SpinLineCompactTest
import ClassicalFPP.SectionSevenEvaluation
import ClassicalFPP.SectionSixOccurrence

/-! The simultaneous signs on an inducing line are determined by the compact
type at the origin and the existence of lifts to the compact Levi. -/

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


theorem ordinary_point_signs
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
    {Ω : SpinPairMap (c+d) c K}
    {F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] End ℂ (standardSpace (Fin (c+d)))}
    {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ (standardSpace (Fin c))}
    {ε δ : ℂ}
    (r : Representation.Equiv ((typeAt κ μ).dual.comp Ω.p) ((Ω.first F ε).tprod (Ω.second G δ)))
    (hL : ∀ s, ∃ b : B →ₐ[ℂ] ℂ,
      (κ (Ω.p (Ω.lift (firstAxes c d) s))⁻¹).ofConv = b.comp (r₀).toAlgHom) :
    ∃ η : Signs c →* ℤˣ, ∀ s, ∃ b : B →ₐ[ℂ] ℂ,
      (κ (Ω.p (Ω.lift (firstAxes c d) s))⁻¹).ofConv = b.comp (r₀).toAlgHom ∧
      ∀ v, atPoint b Z.coaction v = ((η s).val : ℂ) • v := by
  letI : FiniteDimensional ℂ Z.V := Module.finite_of_finrank_pos (by rw [hZ]; norm_num)
  let f := LinearEquiv.ofFinrankEq Z.V ℂ (hZ.trans (Module.finrank_self ℂ).symm)
  obtain ⟨C,_,_,he⟩ := ordinary_scalar_action N Z κ hP hκ hspan hinter χ hc ζ hr hk hχ
    f.toLinearMap f.injective
  obtain ⟨m,hm⟩ := ho
  let β := (preserves_spinRow F (firstAxes c d) ε).diagonalAction
    (preserves_spinRow G (Function.Embedding.refl _) δ)
  refine (restriction C).signs_of_lifts r (Ω.lift (firstAxes c d)) β ?_
    (fun b : B →ₐ[ℂ] ℂ ↦ atPoint b Z.coaction) hZ
    (fun s b ↦ (κ (Ω.p (Ω.lift (firstAxes c d) s))⁻¹).ofConv = b.comp (r₀).toAlgHom)
    hL (fun s b z hb hz ↦ he _ b z hb hz) m hm
  intro s
  rw [Representation.tprod_apply]
  rw [Ω.first_signs,Ω.second_signs]
  rfl

end ClassicalFPP.SectionSeven
