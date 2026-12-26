import ClassicalFPP.RationalSimpleSubcomodule

/-! Rational simplicity from irreducibility for an isomorphic acting Lie algebra. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open LieAlgebra LieModule
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.RationalComodule

/-- A rational subrepresentation is simple when its underlying space is an
irreducible Lie submodule for an isomorphic acting Lie algebra and the two
actions agree through that isomorphism. -/
theorem simple_subcomodule_of_equiv_irreducible_carrier
    {B V K : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    [LieRing K] [LieAlgebra ℂ K] [LieRingModule K V] [LieModule ℂ K V]
    (e : AlgebraicGroupLieAlgebra ℂ B ≃ₗ⁅ℂ⁆ K)
    (hact : ∀ D : AlgebraicGroupLieAlgebra ℂ B, ∀ v : V,
      lieAction V D v = ⁅e D, v⁆)
    (N : LieSubmodule ℂ K V) (S : TauCeti.Subcomodule ℂ B V)
    (hcarrier : S.toSubmodule = N.toSubmodule)
    (hNI : LieModule.IsIrreducible ℂ K N) :
    letI := S.instComodule
    Nontrivial S ∧ ∀ T : TauCeti.Subcomodule ℂ B S, T = ⊥ ∨ T = ⊤ := by
  letI := S.instComodule
  letI : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) S :=
    LieRingModule.compLieHom S (lieAction S)
  letI : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) S :=
    LieModule.compLieHom S (lieAction S)
  let f : S ≃ₗ[ℂ] N :=
    { toFun := fun x => ⟨x.val, by
          change x.val ∈ N.toSubmodule
          rw [← hcarrier]
          exact x.property⟩
      invFun := fun x => ⟨x.val, by
          change x.val ∈ S.toSubmodule
          rw [hcarrier]
          exact x.property⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  have hf (X : K) (x : S) : f (⁅e.symm X, x⁆) = ⁅X, f x⁆ := by
    apply Subtype.ext
    have hd := differential_natural (e.symm X) S.subtype x
    have ha := hact (e.symm X) x.val
    change lieAction V (e.symm X) x.val = (lieAction S (e.symm X) x).val at hd
    exact hd.symm.trans (by
      change lieAction V (e.symm X) x.val = ⁅X, x.val⁆
      simpa only [e.apply_symm_apply] using ha)
  haveI : Nontrivial N := by
    by_contra hn
    haveI : Subsingleton N := not_nontrivial_iff_subsingleton.mp hn
    letI : LieModule.IsIrreducible ℂ K N := hNI
    have htop : (⊤ : LieSubmodule ℂ K N) = ⊥ :=
      (LieSubmodule.eq_bot_iff (N := ⊤)).mpr
        (by intro v _; exact Subsingleton.elim v 0)
    exact (top_ne_bot : (⊤ : LieSubmodule ℂ K N) ≠ ⊥) htop
  letI : Nontrivial S := f.toEquiv.nontrivial
  have hSI : LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) S := by
    apply LieModule.IsIrreducible.mk
    intro T hT
    let U : LieSubmodule ℂ K N :=
      { T.toSubmodule.map f.toLinearMap with
        lie_mem := by
          intro X y hy
          obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
          have hTx := T.lie_mem (x := e.symm X) hx
          apply Submodule.mem_map.mpr
          exact ⟨⁅e.symm X, x⁆, hTx, hf X x⟩ }
    rcases (show U = ⊥ ∨ U = ⊤ from by
      letI : LieModule.IsIrreducible ℂ K N := hNI
      exact IsSimpleOrder.eq_bot_or_eq_top U) with hU | hU
    · exfalso
      apply hT
      apply LieSubmodule.toSubmodule_injective
      apply (Submodule.eq_bot_iff T.toSubmodule).mpr
      intro x hx
      have hfx : f x ∈ U.toSubmodule := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hU] at hfx
      exact f.injective (by simpa using hfx)
    · apply LieSubmodule.toSubmodule_injective
      apply top_unique
      intro x _
      have hfx : f x ∈ U.toSubmodule := by rw [hU]; trivial
      obtain ⟨y, hy, hfy⟩ := Submodule.mem_map.mp hfx
      exact f.injective hfy ▸ hy
  exact simple_of_lieIrreducible hSI

end ClassicalFPP.RationalComodule
