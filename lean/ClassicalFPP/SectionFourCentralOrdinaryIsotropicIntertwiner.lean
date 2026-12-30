import ClassicalFPP.SectionFourCentralOrdinaryIsotropicFlag
import ClassicalFPP.SectionFourSignPlaneExtremalMap

/-! Compact intertwining for the prescribed extremal exterior coefficients. -/

noncomputable section

open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n k : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "R" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "V" => Fin n → ℂ
local notation "E" => (⋀[ℂ]^(s + k) V) ⊗[ℂ] (⋀[ℂ]^s V)
local notation "Line" => centralOrdinaryLineIndices (n := n) s
local notation "compact" => fun i : Fin s ↦
  centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt

/-- The extremal part of the inducing tensor maps equivariantly into
the highest-weight summand of the determinant-twisted exterior tensor.
The map takes each oriented vector to the indicated flag. -/
theorem centralOrdinaryIsotropicExterior_extremalIntertwiner
    {l : Type*} [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates R l} [P.Presentation]
    {Z : Representations P} {π : Fin s → l →ₗ⁅ℂ⁆ RealPlane.planeLie}
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (S : Finset Line) (L : Fin k ≃ S)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ : Fin s ↦ 2) π
      (compact) (centralOrdinarySubsetSign s hs Sᶜ))
    (c : TauCeti.Comodule ℂ A X) (h : s + k ≤ n)
    (f : X →ₗ[ℂ] E) (hf : Function.Injective f)
    (hcol : f.rTensor A ∘ₗ c.coact =
      (centralNativeExteriorTensorDetInverse n (s + k) s).coact ∘ₗ f)
    (hv : centralExteriorHighestVector h ⊗ₜ[ℂ]
      centralExteriorHighestVector ((Nat.le_add_right s k).trans h) ∈ f.range) :
    let c' := corestrictRationalComodule (φ).toCoalgHom c
    ∃ M : Z.V →ₗ[ℂ] X,
      M ≠ 0 ∧ M.rTensor R ∘ₗ Z.coact = c'.coact ∘ₗ M ∧
      ∀ u : Fin s → Bool, f (M (Z₀.orientedExtremalVector u)) =
        centralOrdinaryIsotropicExteriorVector s hs (fun i ↦ (L i).val) (fun i ↦ if u i then 0 else 1) := by
  intro c'
  let T : TauCeti.Comodule ℂ A E := centralNativeExteriorTensorDetInverse n (s + k) s
  let d : TauCeti.Comodule ℂ R E := corestrictRationalComodule (U := E) (φ).toCoalgHom T
  let L' : Fin k ↪ Line := L.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let z (u : Fin s → Bool) : E :=
    centralOrdinaryIsotropicExteriorVector s hs L' (fun i ↦ if u i then 0 else 1)
  let e := LinearEquiv.ofInjective f hf
  let v (u : Fin s → Bool) : X :=
    e.symm ⟨z u, centralOrdinaryIsotropicExteriorVector_mem_flag_range s hs c h L' _ f hcol hv⟩
  have hfz (u : Fin s → Bool) : f (v u) = z u := by
    exact congrArg Subtype.val (e.apply_symm_apply _)
  let _ := c
  let _ := T
  let F : Hom ℂ A X E := ⟨f, hcol⟩
  have hf' (x : X) : f.rTensor R (c'.coact x) = d.coact (f x) :=
    (corestrictHom (φ).toCoalgHom F).map_coact_apply x
  have hχ : ((centralOrdinarySubsetSign s hs Sᶜ : GroupLike ℂ R) : R) =
      ∏ q ∈ Sᶜ, (centralOrdinaryLineCharacter s hs q : R) :=
    map_prod (GroupLike.valMonoidHom ℂ R) _ _
  have hz (u : Fin s → Bool) : c'.coact (v u) =
      ∑ t : Fin s → Bool, v t ⊗ₜ[ℂ]
        (((centralOrdinarySubsetSign s hs Sᶜ : GroupLike ℂ R) : R) *
          ∏ i, (compact) i (RealPlane.planeOrthogonalGenericMatrix.det *
            RealPlane.planeOrthogonalPowerCoefficient 2 (t i) (u i))) := by
    let _ : Module.Free ℂ R := Module.Free.of_divisionRing ℂ R
    let _ : Module.Flat ℂ R := Module.Flat.of_free
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := R) f hf
    rw [hf', hfz, map_sum]
    simp only [LinearMap.rTensor_tmul, hfz, hχ]
    exact centralOrdinaryIsotropicExteriorVector_detInverse_coact s hs S L u
  let M := Z₀.extremalLinearMap v
  have hM (u : Fin s → Bool) : f (M (Z₀.orientedExtremalVector u)) = z u :=
    (congrArg f (Z₀.extremalLinearMap_orientedExtremalVector v u)).trans (hfz u)
  refine ⟨M, ?_, Z₀.extremalLinearMap_colinear v c' hz, hM⟩
  intro hzero
  let u : Fin s → Bool := fun _ ↦ true
  have hn : z u ≠ 0 := centralOrdinaryIsotropicExteriorVector_ne_zero s hs h L' _
  apply hn
  have he := hM u
  rw [hzero, LinearMap.zero_apply, map_zero] at he
  exact he.symm

end ClassicalFPP.SectionFour
