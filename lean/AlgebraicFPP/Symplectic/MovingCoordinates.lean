import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.OrdinaryMovingFibre
import AlgebraicFPP.Symplectic.PrincipalFibreMultiplicity

noncomputable section
open TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem exists_moving_family_of_fixed_coordinates
    {A g U W V T E : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [dU : TauCeti.Comodule ℂ A U] [dW : TauCeti.Comodule ℂ A W]
    {P : GKCoordinates A g} [P.Presentation] (J : T → Representations.{0} P)
    (ev : ∀ t, (J t).V →ₗ[ℂ] V) (shift : T → E → ℂ → T)
    (a : E → g → ℂ) (q : W →ₗ[ℂ] V)
    (hcoord : ∃ I : Hom ℂ A U W, Function.Bijective I ∧
      ∀ t, letI := (J t).coaction
        ∃ f : Hom ℂ A U (J t).V, f ≠ 0 ∧ ∀ u, ev t (f u) = q (I u))
    (hmove : ∀ t e v,
      letI := (J t).coaction
      letI := (J (shift t e v)).coaction
      ∀ (f₁ : Hom ℂ A U (J t).V) (f₂ : Hom ℂ A U (J (shift t e v)).V),
        (∀ u, ev t (f₁ u) = ev (shift t e v) (f₂ u)) →
        ∀ X u, ev (shift t e v) ((J (shift t e v)).action X (f₂ u)) -
          ev t ((J t).action X (f₁ u)) = (v * a e X) • ev t (f₁ u)) :
    ∃ I : Hom ℂ A U W, Function.Bijective I ∧
      ∃ f : ∀ t, letI := (J t).coaction; Hom ℂ A U (J t).V,
        (∀ t, letI := (J t).coaction; f t ≠ 0) ∧
        ∀ t e v,
          letI := (J t).coaction
          letI := (J (shift t e v)).coaction
          ∀ X u, ev (shift t e v) ((J (shift t e v)).action X (f (shift t e v) u)) -
            ev t ((J t).action X (f t u)) = (v * a e X) • q (I u) := by
  obtain ⟨I, hI, hfamily⟩ := hcoord
  choose f hf₀ hfe using hfamily
  refine ⟨I, hI, f, hf₀, ?_⟩
  intro t e v
  intro X u
  have hsame := fun w : U ↦ (hfe t w).trans (hfe (shift t e v) w).symm
  have h := hmove t e v (f t) (f (shift t e v)) hsame X u
  exact h.trans (congrArg (fun z : V ↦ (v * a e X) • z) (hfe t u))

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {a : Type} [AddCommGroup a] [Module ℂ a]
  (D : OrdinaryInduction.SplitData N a) (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U]

variable
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : N.parabolicData.compact.coordinate = r)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hd : Disjoint N.parabolicData.parabolic.toSubmodule P.k.toSubmodule)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)

include hr hA hspan hd


/-- Given a compact coefficient at the identity, simultaneous choices
of its extensions satisfy the affine action formula on every line. -/
abbrev ordinary_moving_coordinates
    {E : Type} (direction : E → Module.Dual ℂ a)
    (ζ : E → Module.Dual ℂ (ℂ ⊗[ℝ] g₀))
    (hp : ∀ e (Y : N.parabolicData.parabolic), direction e (D.projection Y) = ζ e Y.val)
    (hk : ∀ e (Y : P.k), ζ e Y.val = 0)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) W) (T : W →ₗ[ℂ] Z.V)
    (h :
      let _ := c
      let _ := d
      let _ : TauCeti.Comodule ℂ B U := Corestrict r.toCoalgHom
      let _ := Z.coaction
      ∃ (I : Hom ℂ (ℂ ⊗[ℝ] A₀) U W) (F : Hom ℂ B U Z.V),
        Function.Bijective I ∧ F ≠ 0 ∧ ∀ v, F v = T (I v)) :=
  letI := c
  letI := d
  exists_moving_family_of_fixed_coordinates (P := P.pairCoordinates)
    (fun ν ↦ (N.parameterFunctor (D.character ν) P.preservesBracket).obj Z)
    (fun ν ↦ N.parameterEvaluation P.preservesBracket (D.character ν) Z)
    (fun ν e v ↦ ν + v • direction e) (fun e X ↦ ζ e X) T
    (P.ordinary_principal_coordinate N D Z r hr hA hspan hd c d T h)
    (fun ν e v ↦ P.ordinary_moving_fibre N D Z ν (direction e) v (ζ e) hspan (hp e) (hk e))

end ClassicalFPP.CartanPair
