import AlgebraicFPP.Symplectic.OrdinaryPrincipalEvaluation

/-! Prescribed evaluation and multiplicity in a minimal ordinary series. -/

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

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {a : Type u} [AddCommGroup a] [Module ℂ a]
  (D : OrdinaryInduction.SplitData N a) (Z : Representations.{u} M)
  {U : Type u} [AddCommGroup U] [Module ℂ U]

variable
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : N.parabolicData.compact.coordinate = r)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hd : Disjoint N.parabolicData.parabolic.toSubmodule P.k.toSubmodule)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)

include hr hA hspan hd

/-- A nonzero prescribed coordinate of a compact type in the inducing
representation is attained at the identity, at every inducing parameter. -/
theorem ordinary_principal_coordinate
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) W) (T : W →ₗ[ℂ] Z.V)
    (h :
      let _ := c
      let _ := d
      let _ : TauCeti.Comodule ℂ B U := Corestrict r.toCoalgHom
      let _ := Z.coaction
      ∃ (I : Hom ℂ (ℂ ⊗[ℝ] A₀) U W) (F : Hom ℂ B U Z.V),
        Function.Bijective I ∧ F ≠ 0 ∧ ∀ v, F v = T (I v)) :
    let _ := c
    let _ := d
    ∃ I : Hom ℂ (ℂ ⊗[ℝ] A₀) U W, Function.Bijective I ∧ ∀ ν : Module.Dual ℂ a,
      let X := (N.parameterFunctor (D.character ν) P.preservesBracket).obj Z
      let _ := X.coaction
      ∃ f : Hom ℂ (ℂ ⊗[ℝ] A₀) U X.V, f ≠ 0 ∧
        ∀ v, N.parameterEvaluation P.preservesBracket (D.character ν) Z (f v) = T (I v) := by
  let _ := c
  let _ := d
  let _ : TauCeti.Comodule ℂ B U := Corestrict r.toCoalgHom
  let _ := Z.coaction
  obtain ⟨I, F, hI, hF, heF⟩ := h
  refine ⟨I, hI, ?_⟩
  intro ν X
  let _ := X.coaction
  obtain ⟨e, he⟩ := P.ordinary_principal_evaluation N D Z r hr hA hspan hd c ν
  refine ⟨e.symm F, ?_, ?_⟩
  · intro hz
    exact hF (e.symm.injective (hz.trans (map_zero e.symm).symm))
  · intro v
    exact (he (e.symm F) v).symm.trans
      ((DFunLike.congr_fun (e.apply_symm_apply F) v).trans (heF v))

/-- The compact multiplicity is independent of the continuous parameter. -/
theorem ordinary_principal_multiplicity
    (ν : Module.Dual ℂ a) :
    let X := (N.parameterFunctor (D.character ν) P.preservesBracket).obj Z
    let _ := c
    let _ := X.coaction
    let _ : TauCeti.Comodule ℂ B U := Corestrict r.toCoalgHom
    let _ := Z.coaction
    Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) U X.V) =
      Module.finrank ℂ (Hom ℂ B U Z.V) := by
  obtain ⟨e, _⟩ := P.ordinary_principal_evaluation N D Z r hr hA hspan hd c ν
  exact e.finrank_eq

end ClassicalFPP.CartanPair
