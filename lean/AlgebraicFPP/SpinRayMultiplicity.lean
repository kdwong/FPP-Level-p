import AlgebraicFPP.SpinInducingMultiplicity

/-! The multiplicity of the prescribed lowest type in every member of the
ordinary series, before passage to the simple constituent. -/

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
open SectionSix Module Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (K : ABPTV.CompactRealization A) [MeasurableSpace K.K] [BorelSpace K.K] [PreconnectedSpace K.K]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "r₀" => N.parabolicData.compact.coordinate
variable {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A}
  {allowed : CompactType A → Prop}

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : OrdinaryInduction.SplitData N a)
  (ν ξ : Dual ℂ a)
  (J : Ray → HC.{0} ρP.pair)
local notation "ray₀" => ordinaryRay N Z (splitLine N S ν ξ)
local notation "J₀" => fun t ↦ ABPTV.inCoordinates (P := P.pairCoordinates) ρP (J t)

def SpinMultiplicityOne
    {Q : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [Q.Presentation]
    (Y : Ray → Representations.{0} Q) (δ : CompactType A) : Prop :=
  ∀ t, letI := δ.action
       letI := (Y t).coaction
       finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin δ.dim → ℂ) (Y t).V) = 1

theorem OrdinarySpinRows.ray_multiplicity
    (hP : P.AdjointDefinedOverReal)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hζ : ∀ x : p, ζ x.val = ξ (S.projection x))
    (hZ : finrank ℂ Z.V = 1)
    (hsub : Representations.IsSubquotient ((J₀) origin) ((ray₀) origin))
    (ho : μ.Occurs ((J₀) origin).coaction)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (R : OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed) :
    SpinMultiplicityOne (ray₀) μ := by
  have hm := OrdinarySpinRows.inducingMultiplicityOne N Z K S ν ξ J hP hspan hinter
    ζ hr hk hζ hZ hsub ho hd hI R
  intro t
  exact P.inducing_multiplicity_one M N ρP.separates hspan hinter (r₀) rfl Z
    (splitLine N S ν ξ (t.val : ℂ)) (S.compact_trivial _) μ.action hm

end ClassicalFPP.SectionSeven
