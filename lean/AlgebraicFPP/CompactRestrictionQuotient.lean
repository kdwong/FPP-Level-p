import ClassicalFPP.RationalCofree
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.InjectiveCorestriction
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import SharedGK.RationalRepresentations.Reductivity

/-! The quotient form of the restriction theorem for a closed reductive subgroup. -/

noncomputable section
open WithConv TauCeti.Comodule
open scoped TensorProduct MonoidAlgebra
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.RationalComodule

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

private theorem exists_rational_retraction
    (hB : AlgebraicPointsSeparate B) (hred : IsLinearlyReductive.{0} B)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B V)
    (f : letI := c; letI := d; Hom ℂ B W V) (hf : Function.Injective f) :
    letI := c
    letI := d
    ∃ r : Hom ℂ B V W, ∀ w, r (f w) = w := by
  letI := c
  letI := d
  let K := WithConv (B →ₐ[ℂ] ℂ)
  let π := pointRepresentation c
  let σ := pointRepresentation d
  let F := Representation.IntertwiningMap.equivLinearMapAsModule π σ (pointHomEquiv hB c d f)
  letI : IsSemisimpleModule ℂ[K] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (pointRepresentation_semisimple hB hred d)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property F
    (show Function.Injective F from hf) (LinearMap.id («R» := ℂ[K]) (M := π.asModule))
  exact ⟨(pointHomEquiv hB d c).symm
    ((Representation.IntertwiningMap.equivLinearMapAsModule σ π).symm r),
    fun x ↦ LinearMap.congr_fun hr x⟩

section
variable {W : Type} [AddCommGroup W] [Module ℂ W] (φ : A →ₗc[ℂ] B)

local notation "Cof" A => cofree (B := A) (H := W)
local notation "Res" c => corestrictRationalComodule φ c

private def mapCofree :
    letI := Res (Cof A)
    letI := Cof B
    Hom ℂ B (W ⊗[ℂ] A) (W ⊗[ℂ] B) :=
  letI := Res (Cof A)
  cofreeLift (B := B) (cofreeCounit (B := A))

private theorem mapCofree_toLinearMap :
    letI := Res (Cof A)
    letI := Cof B
    (mapCofree (W := W) φ).toLinearMap = φ.toLinearMap.lTensor W := by
  letI := Res (Cof A)
  letI := Cof B
  apply LinearMap.ext
  intro z
  change (cofreeCounit (B := A) (H := W)).rTensor B
      (φ.toLinearMap.lTensor (W ⊗[ℂ] A) ((Cof A).coact z)) =
    φ.toLinearMap.lTensor W z
  let q := cofreeCounit (B := A) (H := W)
  have he : (q.rTensor B).comp (φ.toLinearMap.lTensor (W ⊗[ℂ] A)) =
      (φ.toLinearMap.lTensor W).comp (q.rTensor A) := by
    apply TensorProduct.ext'
    intro x y
    rfl
  exact (LinearMap.congr_fun he ((Cof A).coact z)).trans
    (congrArg (φ.toLinearMap.lTensor W) (cofreeCounit_coact z))
end

/-- Let the compact subgroup be closed and linearly reductive. Each vector in a
rational representation of the subgroup is the image of a vector in a
finite-dimensional representation of the ambient group under a subgroup map. -/
theorem exists_finite_restriction_preimage (φ : A →ₗc[ℂ] B) (hs : Function.Surjective φ)
    (hB : AlgebraicPointsSeparate B) (hred : IsLinearlyReductive.{0} B)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : TauCeti.Comodule ℂ B V) (v : V) :
    ∃ (k : ℕ) (σ : TauCeti.Comodule ℂ A (Fin k → ℂ)),
      letI := σ
      letI := corestrictRationalComodule φ σ
      letI := ρ
      ∃ (f : Hom ℂ B (Fin k → ℂ) V) (z : Fin k → ℂ), f z = v := by
  letI := ρ
  letI := cofree (B := A) (H := V)
  letI := cofree (B := B) (H := V)
  letI := corestrictRationalComodule φ (cofree (B := A) (H := V))
  let i := cofreeLift (B := B) (LinearMap.id : V →ₗ[ℂ] V)
  have hi : Function.Injective i := by
    intro x y h
    have hc (w : V) : cofreeCounit (B := B) (i w) = w :=
      cofreeLift_counit (B := B) (LinearMap.id : V →ₗ[ℂ] V) w
    exact (hc x).symm.trans ((congrArg (cofreeCounit (B := B) (H := V)) h).trans (hc y))
  obtain ⟨r,hr⟩ := exists_rational_retraction hB hred ρ (cofree (B := B) (H := V)) i hi
  let p := mapCofree (W := V) φ
  have hp : Function.Surjective p.toLinearMap := by
    rw [mapCofree_toLinearMap]
    exact LinearMap.lTensor_surjective V hs
  obtain ⟨y,hy⟩ := hp (i v)
  obtain ⟨Y,hY,hyY⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_of_fg
    (R := ℂ) (C := A) (M := V ⊗[ℂ] A) (Submodule.span ℂ {y}) (Submodule.fg_span_singleton y)
  letI : Module.Finite ℂ Y := hY
  letI := Y.instComodule
  letI := corestrictRationalComodule φ Y.instComodule
  let y' : Y := ⟨y,hyY (Submodule.subset_span (Set.mem_singleton y))⟩
  let k := Module.finrank ℂ Y
  let e : (Fin k → ℂ) ≃ₗ[ℂ] Y := (Module.finBasis ℂ Y).equivFun.symm
  let σ := transport Y.instComodule e
  letI := σ
  letI := corestrictRationalComodule φ σ
  let j := Y.subtype.comp (transportHom Y.instComodule e)
  refine ⟨k,σ,r.comp (p.comp (corestrictHom φ j)),e.symm y',?_⟩
  change r (p (e (e.symm y') : Y)) = v
  rw [e.apply_symm_apply]
  exact (congrArg r hy).trans (hr v)

end ClassicalFPP.RationalComodule
