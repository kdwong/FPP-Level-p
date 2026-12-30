import ClassicalFPP.RationalCoinduction
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.PairCategory

/-! The degree-zero Zuckerman lift on the first factor of an external tensor product. -/

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

section Linear

variable {D E H M : Type u} [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup M] [Module ℂ M]

theorem tensor_eq_of_dual_components {U : Type u} [AddCommGroup U] [Module ℂ U]
    {a b : U ⊗[ℂ] E}
    (h : ∀ l : Module.Dual ℂ E, LinearMap.tensorComponent l a = LinearMap.tensorComponent l b) :
    a = b :=
  tensor_eq_of_separating_functionals (fun l : Module.Dual ℂ E ↦ l)
    (fun x y hx ↦ by
      let b := Module.Free.chooseBasis ℂ E
      apply b.repr.injective
      ext i
      exact hx (b.coord i)) h

/-- Contracting the middle factor of a tensor commutes with moving it to
the last factor. -/
private def moveMiddle : (M ⊗[ℂ] E) ⊗[ℂ] H ≃ₗ[ℂ] (M ⊗[ℂ] H) ⊗[ℂ] E :=
  (TensorProduct.assoc ℂ M E H).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ M) (TensorProduct.comm ℂ E H)).trans
      (TensorProduct.assoc ℂ M H E).symm)

private theorem moveMiddle_component (l : Module.Dual ℂ E) (v : (M ⊗[ℂ] E) ⊗[ℂ] H) :
    LinearMap.tensorComponent l (moveMiddle v) = (LinearMap.tensorComponent l).rTensor H v := by
  suffices (LinearMap.tensorComponent l).comp (moveMiddle (M := M) (H := H)).toLinearMap =
      (LinearMap.tensorComponent (M := M) l).rTensor H from LinearMap.congr_fun this v
  apply TensorProduct.ext'
  intro u w
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul a b => simp [moveMiddle, LinearMap.tensorComponent_tmul, TensorProduct.smul_tmul]

private theorem tensorFactorLift (i : D →ₗ[ℂ] M) (hi : Function.Injective i)
    (g : H →ₗ[ℂ] M ⊗[ℂ] E)
    (hg : ∀ l : Module.Dual ℂ E, ∀ v, LinearMap.tensorComponent l (g v) ∈ LinearMap.range i) :
    ∃ f : H →ₗ[ℂ] D ⊗[ℂ] E, (i.rTensor E).comp f = g := by
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(j.rTensor E).comp g, LinearMap.ext fun v ↦ ?_⟩
  apply tensor_eq_of_dual_components
  intro l
  change LinearMap.tensorComponent l (TensorProduct.map i LinearMap.id
    (TensorProduct.map j LinearMap.id (g v))) = _
  simp only [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.comp_apply]
  obtain ⟨x, hx⟩ := hg l v
  rw [← hx]
  exact congrArg i (LinearMap.congr_fun hj x)

end Linear

section FirstFactor

variable {A B g E : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup E] [Module ℂ E]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (Y : Representations.{u} P) (Z : Representations.{u} Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (r : A →ₗ[ℂ] B)

local notation "G" => Z.zuckermanModule hP r
local notation "e" => Z.zuckermanCounit hP r
local notation "i" => RationalAdjunction.cofreeInclusion Z hP Z.action LinearMap.id r
local notation "C" => fun (l : Module.Dual ℂ E) ↦ LinearMap.tensorComponent l

/-- Suppose that contracting a map into `Z ⊗ E` against any functional
on `E` gives a central inducing morphism. Their Zuckerman lifts assemble
into an algebraic tensor, with the original map as counit. -/
theorem exists_zuckermanTensorLift (f : Y.V →ₗ[ℂ] Z.V ⊗[ℂ] E)
    (hf : ∀ l : Module.Dual ℂ E, IntertwinesRestriction LieHom.id r Y Z ((C l).comp f)) :
    ∃ F : Y.V →ₗ[ℂ] (G).V ⊗[ℂ] E, ((e).rTensor E).comp F = f ∧
      ∀ l : Module.Dual ℂ E, Y.Intertwines G ((C l).comp F) := by
  classical
  let U (l : Module.Dual ℂ E) :=
    ((isZuckerman_zuckermanModule Z hP r).2 Y ((C l).comp f) (hf l)).exists.choose
  have hU (l : Module.Dual ℂ E) : Y.Intertwines G (U l) ∧ (e).comp (U l) = (C l).comp f :=
    ((isZuckerman_zuckermanModule Z hP r).2 Y ((C l).comp f) (hf l)).exists.choose_spec
  let V : Y.V →ₗ[ℂ] (Z.V ⊗[ℂ] A) ⊗[ℂ] E :=
    (moveMiddle (M := Z.V) (H := A) (E := E)).toLinearMap.comp ((f.rTensor A).comp Y.coact)
  have hV (l : Module.Dual ℂ E) (v : Y.V) : (C l) (V v) = i (U l v) := by
    change LinearMap.tensorComponent l (moveMiddle (f.rTensor A (Y.coact v))) = _
    rw [moveMiddle_component, ← LinearMap.rTensor_comp_apply]
    have he := RationalAdjunction.cofreeInclusion_intertwiner Z hP Z.action LinearMap.id r
      Y (U l) (hU l).1 v
    change i (U l v) = (((e).comp (U l)).rTensor A) (Y.coact v) at he
    rw [(hU l).2] at he
    exact he.symm
  have hi : Function.Injective i := RationalAdjunction.cofreeInclusion_injective Z hP Z.action LinearMap.id r
  obtain ⟨F, hF⟩ := tensorFactorLift i hi V (fun l v ↦ ⟨U l v, (hV l v).symm⟩)
  have hcomponent (l : Module.Dual ℂ E) : (C l).comp F = U l := by
    apply LinearMap.ext
    intro v
    apply hi
    have hh := congrArg (LinearMap.tensorComponent l) (LinearMap.congr_fun hF v)
    change LinearMap.tensorComponent l (TensorProduct.map i LinearMap.id (F v)) =
      LinearMap.tensorComponent l (V v) at hh
    simpa only [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.comp_apply] using
      hh.trans (hV l v)
  refine ⟨F, LinearMap.ext fun v ↦ ?_, fun l ↦ (hcomponent l).symm ▸ (hU l).1⟩
  apply tensor_eq_of_dual_components
  intro l
  change LinearMap.tensorComponent l (TensorProduct.map e LinearMap.id (F v)) = (C l) (f v)
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.comp_apply]
  exact (congrArg e (LinearMap.congr_fun (hcomponent l) v)).trans (LinearMap.congr_fun (hU l).2 v)

/-- The tensor of the Zuckerman counit with the identity detects
equality of maps whose contractions are central intertwiners. -/
theorem zuckermanTensorLift_unique {F F' : Y.V →ₗ[ℂ] (G).V ⊗[ℂ] E}
    (hF : ∀ l : Module.Dual ℂ E, Y.Intertwines G ((C l).comp F))
    (hF' : ∀ l : Module.Dual ℂ E, Y.Intertwines G ((C l).comp F'))
    (h : ((e).rTensor E).comp F = ((e).rTensor E).comp F') : F = F' := by
  apply LinearMap.ext
  intro v
  apply tensor_eq_of_dual_components
  intro l
  have h₀ : (e).comp ((C l).comp F) = (e).comp ((C l).comp F') := by
    ext w
    have h₁ := congrArg (LinearMap.tensorComponent l) (LinearMap.congr_fun h w)
    change LinearMap.tensorComponent l (TensorProduct.map e LinearMap.id (F w)) =
      LinearMap.tensorComponent l (TensorProduct.map e LinearMap.id (F' w)) at h₁
    simpa only [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.comp_apply] using h₁
  exact LinearMap.congr_fun ((isZuckerman_zuckermanModule Z hP r).map_ext (hF l) (hF' l) h₀) v

end FirstFactor

section FiniteExterior

variable {A g E : Type u} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {P : GKCoordinates A g} [P.Presentation]

/-- A map into the tensor product of an injective module with a finite
exterior space extends across an injection which intertwines the first
pair. Every contraction of the extension is still an intertwiner. -/
theorem exists_tensorExtension_of_finite {X Y I : Representations.{u} P}
    (hI : I.IsInjective) (j : X.V →ₗ[ℂ] Y.V) (hj : X.Intertwines Y j)
    (hjinj : Function.Injective j) (f : X.V →ₗ[ℂ] I.V ⊗[ℂ] E)
    (hf : ∀ l : Module.Dual ℂ E, X.Intertwines I ((LinearMap.tensorComponent l).comp f)) :
    ∃ F : Y.V →ₗ[ℂ] I.V ⊗[ℂ] E, F.comp j = f ∧
      ∀ l : Module.Dual ℂ E, Y.Intertwines I ((LinearMap.tensorComponent l).comp F) := by
  classical
  let b := Module.finBasis ℂ E
  choose H hH hHj using fun k ↦ hI X Y j ((LinearMap.tensorComponent (b.coord k)).comp f)
    hj hjinj (hf (b.coord k))
  let F : Y.V →ₗ[ℂ] I.V ⊗[ℂ] E :=
    ∑ k, ((TensorProduct.mk ℂ I.V E).flip (b k)).comp (H k)
  have hF (l : Module.Dual ℂ E) (v : Y.V) :
      LinearMap.tensorComponent l (F v) = ∑ k, l (b k) • H k v := by
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, map_sum, LinearMap.tensorComponent_tmul]
  refine ⟨F, ?_, fun l ↦ ?_⟩
  · apply LinearMap.ext
    intro v
    apply tensor_eq_of_separating_functionals (fun k ↦ b.coord k)
      (fun x y he ↦ by apply b.repr.injective; ext k; exact he k)
    intro k
    change LinearMap.tensorComponent (b.coord k) (F (j v)) = _
    rw [hF]
    simpa only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_pos,
      LinearMap.comp_apply] using
      LinearMap.congr_fun (hHj k) v
  · let H' (k : Fin (Module.finrank ℂ E)) : Y ⟶ I := ofMap (H k) (hH k)
    let forget : (Y ⟶ I) →ₗ[ℂ] (Y.V →ₗ[ℂ] I.V) :=
      { toFun := linearMap
        map_add' := fun _ _ ↦ linearMap_add _ _
        map_smul' := fun _ _ ↦ linearMap_smul _ _ }
    have he : (LinearMap.tensorComponent l).comp F =
        forget (∑ k, l (b k) • H' k) := by
      ext v
      rw [LinearMap.comp_apply, hF, map_sum]
      simp [forget, H', LinearMap.sum_apply]
      rfl
    rw [he]
    exact morphism_intertwines _

end FiniteExterior

end ClassicalFPP.Representations
