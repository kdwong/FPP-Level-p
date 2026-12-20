import ClassicalFPP.CompactRelativeCoefficientChainMap

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {B W W' U U' : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  (c : TauCeti.Comodule ℂ B W) (c' : TauCeti.Comodule ℂ B W')
  (d : TauCeti.Comodule ℂ B U) (d' : TauCeti.Comodule ℂ B U')

local instance changeLieChainsAddGroup {V E : Type u}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains V E n) := TensorProduct.addCommGroup

variable (hB : AlgebraicPointsSeparate B)
  (g : letI := c; letI := c'; Hom ℂ B W W')
  (f : letI := d; letI := d'; Hom ℂ B U U')

/-- A colinear map on each factor gives the actual exterior chain map. -/
def exteriorChainComoduleHom (n : ℕ) :
    letI := rationalChainComodule c d n
    letI := rationalChainComodule c' d' n
    Hom ℂ B (Chains W U n) (Chains W' U' n) := by
  letI := c; letI := c'; letI := d; letI := d'
  letI := rationalChainComodule c d n
  letI := rationalChainComodule c' d' n
  refine ⟨exteriorChainMap g.toLinearMap f.toLinearMap n,
    colinear_of_algebraicPoints hB _ ?_⟩
  intro p z
  have he : (exteriorChainMap g.toLinearMap f.toLinearMap n).comp
      (atPoint p (rationalChainComodule c d n)) =
      (atPoint p (rationalChainComodule c' d' n)).comp
        (exteriorChainMap g.toLinearMap f.toLinearMap n) := by
    apply chainMap_ext
    intro v u
    simp only [LinearMap.comp_apply, atPoint_rationalChainComodule, exteriorChainMap_apply]
    apply congrArg₂ (fun (a : ⋀[ℂ]^n W') (b : U') ↦ a ⊗ₜ[ℂ] b)
    · apply congrArg (exteriorPower.ιMulti ℂ n)
      funext i
      exact (atPoint_natural p g.toLinearMap g.map_coact (v i)).symm
    · exact (atPoint_natural p f.toLinearMap f.map_coact u).symm
  exact LinearMap.congr_fun he z

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (ρ' : W' →ₗ[ℂ] Module.End ℂ U') (b' : W' →ₗ[ℂ] W' →ₗ[ℂ] W')
  (H : Submodule ℂ W) (H' : Submodule ℂ W')
  (hg : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c (b x y) = b (atPoint p c x) (atPoint p c y))
  (hf : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hg' : ∀ (p : B →ₐ[ℂ] ℂ) x y, atPoint p c' (b' x y) = b' (atPoint p c' x) (atPoint p c' y))
  (hf' : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d' (ρ' x u) = ρ' (atPoint p c' x) (atPoint p d' u))
  (hH : ∀ p : B →ₐ[ℂ] ℂ, H ≤ H.comap (atPoint p c))
  (hH' : ∀ p : B →ₐ[ℂ] ℂ, H' ≤ H'.comap (atPoint p c'))
  (gbracket : ∀ x y, g (b x y) = b' (g x) (g y))
  (fρ : ∀ x u, f (ρ x u) = ρ' (g x) (f u))
  (gH : H ≤ H'.comap g.toLinearMap)

local notation "R" => rationalRelativeRelations c d ρ b H hB hg hf hH
local notation "R'" => rationalRelativeRelations c' d' ρ' b' H' hB hg' hf' hH'
local notation "C" => CompactRelativeChains c d ρ b H hB hg hf hH
local notation "C'" => CompactRelativeChains c' d' ρ' b' H' hB hg' hf' hH'
local notation "p" => compactRelativeAbsoluteProjection c d ρ b H hB hg hf hH
local notation "p'" => compactRelativeAbsoluteProjection c' d' ρ' b' H' hB hg' hf' hH'

set_option maxHeartbeats 700000 in
/-- The actual exterior map descends as a rational morphism of relative
chain quotients, before rational compact coinvariants are taken. -/
def rationalRelativeChainHom (n : ℕ) :
    letI := rationalRelativeChainComodule c d ρ b H hB hg hf hH n
    letI := rationalRelativeChainComodule c' d' ρ' b' H' hB hg' hf' hH' n
    Hom ℂ B (RelativeChains ρ b H n) (RelativeChains ρ' b' H' n) := by
  letI := c; letI := c'; letI := d; letI := d'
  letI := rationalChainComodule c d n
  letI := rationalChainComodule c' d' n
  letI := rationalRelativeChainComodule c d ρ b H hB hg hf hH n
  letI := rationalRelativeChainComodule c' d' ρ' b' H' hB hg' hf' hH' n
  let F := exteriorChainComoduleHom c c' d d' hB g f n
  let S' := R' n
  letI := RationalComodule.quotient S'
  let G : Hom ℂ B (Chains W U n) (Chains W' U' n ⧸ S'.carrier) := (quotientMap S').comp F
  refine liftQuotient (R n) G ?_
  intro v hv
  apply LinearMap.mem_ker.mpr
  change S'.carrier.mkQ (exteriorChainMap g.toLinearMap f.toLinearMap n v) = 0
  apply Submodule.Quotient.mk_eq_zero _ |>.mpr
  exact exteriorChainMap_respects_relativeRelations ρ b ρ' b' g.toLinearMap f.toLinearMap
    gbracket fρ H H' gH n hv

/-- A morphism of rational Lie pairs with coefficients induces a map on
compact relative chains. Both the Lie and coefficient factors may change. -/
def compactRelativeMap (n : ℕ) : C n →ₗ[ℂ] C' n :=
  letI := rationalRelativeChainComodule c d ρ b H hB hg hf hH n
  letI := rationalRelativeChainComodule c' d' ρ' b' H' hB hg' hf' hH' n
  CompactHecke.coinvariantMap
    (rationalRelativeChainHom c c' d d' hB g f ρ b ρ' b' H H' hg hf hg' hf' hH hH' gbracket fρ gH n)

local notation "F" => compactRelativeMap c c' d d' hB g f ρ b ρ' b' H H'
  hg hf hg' hf' hH hH' gbracket fρ gH

/-- On absolute representatives the map is precisely the exterior map
of the Lie morphism tensored with the coefficient morphism. -/
theorem compactRelativeMap_projection (n : ℕ) (w : Chains W U n) :
    F n (p n w) = p' n (exteriorChainMap g.toLinearMap f.toLinearMap n w) := by
  rfl

variable (hsk : ∀ x y, b y x = -b x y) (hsk' : ∀ x y, b' y x = -b' x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
  (hρ' : ∀ x y u, ρ' x (ρ' y u) = ρ' (b' x y) u + ρ' y (ρ' x u))
  (hb' : ∀ x y z, b' x (b' y z) = b' (b' x y) z + b' y (b' x z))

local notation "K" => compactRelativeChainComplex c d ρ b H hB hg hf hH hsk hρ hb
local notation "K'" => compactRelativeChainComplex c' d' ρ' b' H' hB hg' hf' hH' hsk' hρ' hb'

set_option maxHeartbeats 800000 in
/-- The actual exterior map is a morphism of compact relative complexes. -/
def compactRelativeChainMap : (K) ⟶ (K') where
  f n := ModuleCat.ofHom (F n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := compactRelativeAbsoluteProjection_surjective c d ρ b H hB hg hf hH (j + 1) x
    change ((K').d (j + 1) j).hom (F (j + 1) (p (j + 1) w)) =
      F j (((K).d (j + 1) j).hom (p (j + 1) w))
    rw [compactRelativeMap_projection]
    have hd : (K).d (j + 1) j = ModuleCat.ofHom
        (compactRelativeBoundary c d ρ b H hB hg hf hH hsk hρ hb j) :=
      ChainComplex.of_d (fun n ↦ ModuleCat.of ℂ (C n))
        (fun n ↦ ModuleCat.ofHom (compactRelativeBoundary c d ρ b H hB hg hf hH hsk hρ hb n)) j
    have hd' : (K').d (j + 1) j = ModuleCat.ofHom
        (compactRelativeBoundary c' d' ρ' b' H' hB hg' hf' hH' hsk' hρ' hb' j) :=
      ChainComplex.of_d (fun n ↦ ModuleCat.of ℂ (C' n))
        (fun n ↦ ModuleCat.ofHom (compactRelativeBoundary c' d' ρ' b' H' hB hg' hf' hH' hsk' hρ' hb' n)) j
    rw [hd, hd']
    let e := exteriorChainMap g.toLinearMap f.toLinearMap (j + 1)
    have h₁ := compactRelativeAbsoluteProjection_boundary c' d' ρ' b' H' hB hg' hf' hH'
      hsk' hρ' hb' j (e w)
    have h₂ := compactRelativeAbsoluteProjection_boundary c d ρ b H hB hg hf hH
      hsk hρ hb j w
    have hn := LinearMap.congr_fun
      (exteriorChainMap_boundary ρ b ρ' b' g.toLinearMap f.toLinearMap gbracket fρ hsk hsk' j) w
    exact h₁.trans ((congrArg (p' j) hn.symm).trans
      ((compactRelativeMap_projection c c' d d' hB g f ρ b ρ' b' H H'
        hg hf hg' hf' hH hH' gbracket fρ gH _ _).symm.trans (congrArg (F j) h₂.symm)))

end ClassicalFPP.LieCochain
