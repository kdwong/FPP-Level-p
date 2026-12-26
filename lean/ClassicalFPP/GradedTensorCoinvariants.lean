import ClassicalFPP.CompactCoinvariantKernel
import ClassicalFPP.RationalTangent
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

variable {B U V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
  (H : AlgebraicGroupLieAlgebra ℂ B)

local notation "A[" V "]" => comoduleAction V (toConv (tangentFunctional B H))

/-- The coinvariant class of an eigenvector of an infinitesimal action
vanishes when the eigenvalue is nonzero. -/
theorem coinvariant_mkQ_eq_zero_of_tangent_eigenvalue
    {a : ℂ} (ha : a ≠ 0) {v : V} (hv : A[V] v = a • v) :
    (coinvariantRelations B V).mkQ v = 0 := by
  let p := coinvariantRelations B V
  let f := toConv (tangentFunctional B H)
  have hf : f (1 : B) = 0 := by
    change Coalgebra.counit (H.val 1) = 0
    rw [H.val.map_one_eq_zero, map_zero]
  have h := (coinvariantRelations_le_ker_iff p.mkQ).mp (Submodule.ker_mkQ p).ge f v
  change p.mkQ (A[V] v) = f (1 : B) • p.mkQ v at h
  rw [hv, map_smul, hf, zero_smul] at h
  exact (smul_eq_zero.mp h).resolve_left ha

local instance : TauCeti.Comodule ℂ B (U ⊗[ℂ] W) := tensor ℂ B U W
local instance : TauCeti.Comodule ℂ B (V ⊗[ℂ] W) := tensor ℂ B V W

/-- In a tensor product of two representations spanned by eigenvectors,
only summands with opposite infinitesimal weights can contribute to
coinvariants. If every such summand lifts through the given comodule
morphism on the first factor, the map on tensor coinvariants is surjective. -/
theorem coinvariantMap_tensorMap_surjective_of_eigenspaces
    (f : Hom ℂ B U V)
    (hV : (⨆ a : ℂ, (A[V]).eigenspace a) = ⊤)
    (hW : (⨆ b : ℂ, (A[W]).eigenspace b) = ⊤)
    (hlift : ∀ a b : ℂ, a + b = 0 → ∀ v ∈ (A[V]).eigenspace a,
      ∀ w ∈ (A[W]).eigenspace b, w ≠ 0 → v ∈ LinearMap.range f.toLinearMap) :
    Function.Surjective (coinvariantMap (Hom.tensorMap f (Hom.id ℂ B W))) := by
  let F := coinvariantMap (Hom.tensorMap f (Hom.id ℂ B W))
  let R := LinearMap.range F
  let p := (coinvariantRelations B (V ⊗[ℂ] W)).mkQ
  let p₀ := (coinvariantRelations B (U ⊗[ℂ] W)).mkQ
  have hm (a b : ℂ) (v : V) (w : W) (hv : v ∈ (A[V]).eigenspace a)
      (hw : w ∈ (A[W]).eigenspace b) : p (v ⊗ₜ[ℂ] w) ∈ R := by
    by_cases h : a + b = 0
    · by_cases hw₀ : w = 0
      · rw [hw₀, TensorProduct.tmul_zero, map_zero]
        exact R.zero_mem
      · obtain ⟨u, rfl⟩ := hlift a b h v hv w hw hw₀
        refine ⟨p₀ (u ⊗ₜ[ℂ] w), ?_⟩
        change coinvariantMap (Hom.tensorMap f (Hom.id ℂ B W))
          ((coinvariantRelations B (U ⊗[ℂ] W)).mkQ (u ⊗ₜ[ℂ] w)) = _
        rw [coinvariantMap_mkQ]
        rfl
    · have ha := Module.End.mem_eigenspace_iff.mp hv
      have hb := Module.End.mem_eigenspace_iff.mp hw
      have hd : A[V ⊗[ℂ] W] (v ⊗ₜ[ℂ] w) = (a + b) • (v ⊗ₜ[ℂ] w) := by
        change coactComponent (tangentFunctional B H) (v ⊗ₜ[ℂ] w) = _
        rw [RationalComodule.differential_tensor H]
        change A[V] v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] A[W] w = _
        simp only [ha, hb, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]
      have hz := coinvariant_mkQ_eq_zero_of_tangent_eigenvalue H h hd
      exact hz.symm ▸ R.zero_mem
  have htmul (v : V) (w : W) : p (v ⊗ₜ[ℂ] w) ∈ R := by
    have hv : v ∈ ⨆ a : ℂ, (A[V]).eigenspace a := hV.symm ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => simpa only [TensorProduct.zero_tmul, map_zero] using R.zero_mem
    | add x y _ _ hx hy =>
      simpa only [TensorProduct.add_tmul, map_add] using R.add_mem hx hy
    | mem a v hv =>
      have hw : w ∈ ⨆ b : ℂ, (A[W]).eigenspace b := hW.symm ▸ Submodule.mem_top
      induction hw using Submodule.iSup_induction' with
      | zero => simpa only [TensorProduct.tmul_zero, map_zero] using R.zero_mem
      | add x y _ _ hx hy =>
        simpa only [TensorProduct.tmul_add, map_add] using R.add_mem hx hy
      | mem b w hw => exact hm a b v w hv hw
  intro z
  obtain ⟨x, rfl⟩ := (coinvariantRelations B (V ⊗[ℂ] W)).mkQ_surjective z
  change p x ∈ R
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using R.zero_mem
  | tmul v w => exact htmul v w
  | add x y hx hy => simpa only [map_add] using R.add_mem hx hy

/-- A lower bound on the weights of the second factor gives the complementary
upper bound on the weights of the first factor needed to represent every
tensor coinvariant. -/
theorem coinvariantMap_tensorMap_surjective_of_weight_bound
    (f : Hom ℂ B U V) (c : ℝ)
    (hV : (⨆ a : ℂ, (A[V]).eigenspace a) = ⊤)
    (hW : (⨆ b : ℂ, (A[W]).eigenspace b) = ⊤)
    (hbound : ∀ b : ℂ, b.re < -c → (A[W]).eigenspace b = ⊥)
    (hF : ∀ a : ℂ, a.re ≤ c → (A[V]).eigenspace a ≤ LinearMap.range f.toLinearMap) :
    Function.Surjective (coinvariantMap (Hom.tensorMap f (Hom.id ℂ B W))) := by
  apply coinvariantMap_tensorMap_surjective_of_eigenspaces H f hV hW
  intro a b hab v hv w hw hne
  have hb : -c ≤ b.re := le_of_not_gt (fun h ↦ hne ((Submodule.mem_bot ℂ).mp (hbound b h ▸ hw)))
  have hab' := congrArg Complex.re hab
  rw [Complex.add_re, Complex.zero_re] at hab'
  exact hF a (by linarith) hv

/-- For linearly reductive compact coefficients the preceding weight condition
makes an injective coefficient map an isomorphism on tensor coinvariants. -/
theorem coinvariantMap_tensorMap_bijective_of_weight_bound
    {ι : Type*} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ B)
    (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
    (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
    (f : Hom ℂ B U V) (hf : Function.Injective f.toLinearMap) (c : ℝ)
    (hV : (⨆ a : ℂ, (A[V]).eigenspace a) = ⊤)
    (hW : (⨆ b : ℂ, (A[W]).eigenspace b) = ⊤)
    (hbound : ∀ b : ℂ, b.re < -c → (A[W]).eigenspace b = ⊥)
    (hF : ∀ a : ℂ, a.re ≤ c → (A[V]).eigenspace a ≤ LinearMap.range f.toLinearMap) :
    Function.Bijective (coinvariantMap (Hom.tensorMap f (Hom.id ℂ B W))) := by
  refine ⟨coinvariantMap_injective D hD i₀ h₀ _ ?_,
    coinvariantMap_tensorMap_surjective_of_weight_bound H f c hV hW hbound hF⟩
  change Function.Injective (f.toLinearMap.rTensor W)
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf

end ClassicalFPP.CompactHecke
