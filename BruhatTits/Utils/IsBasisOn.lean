/-
Copyright (c) 2024 Judith Ludwig, Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Judith Ludwig, Christian Merten
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Alternative design for bases of submodules

When working with free submodules and their bases, the type `Basis ι R M`
is inconvenient, because we can't compare bases of different submodules directly,
but always need to pass to the surrounding type.

In this file, we sketch a possible approach to this issue by introducing a typeclass
`IsBasisOn` that states that a family of elements in `V` is a basis of a submodule `M` of `V`.

## Note

This file is unused in this project, since we followed an alternative solution to this problem
by using `b : Basis ι K V` everywhere and the induction principle of equality to replace
occurring submodules by `Submodule.span R (Set.range b)` in proofs using the API
developed in `BruhatTits.Lattice.Constructions`.
-/

variable {R K V ι : Type*} [CommSemiring R] [Semiring K] [Algebra R K]
  [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- An (indexed) family `bᵢ` of elements of `V` is a basis on the `R`-submodule `M`, if
the `bᵢ` are linearly independent and span `M`. -/
class IsBasisOn (b : ι → V) (M : Submodule R V) : Prop where
  linearIndependent' : LinearIndependent R b
  span_range_eq' : Submodule.span R (Set.range b) = M

namespace IsBasisOn

variable (b : ι → V) (M : Submodule R V)

lemma linearIndependent [IsBasisOn b M] : LinearIndependent R b := linearIndependent' M

lemma span_range_eq [IsBasisOn b M] : Submodule.span R (Set.range b) = M := span_range_eq'

lemma mem [IsBasisOn b M] (i : ι) : b i ∈ M := by
  rw [← span_range_eq b M]
  apply Submodule.subset_span
  use i

/-- Restriction of a family `bᵢ` that is a basis on `M` to a family of elements of `M`.-/
def toSubmodule [IsBasisOn b M] (i : ι) : M := ⟨b i, mem b M i⟩

@[simp]
lemma toSubmodule_apply [IsBasisOn b M] (i : ι) : toSubmodule b M i = b i := rfl

lemma linearIndependent_toSubmodule [IsBasisOn b M] :
    LinearIndependent R (toSubmodule b M) := by
  rw [← M.subtype.linearIndependent_iff_of_injOn Subtype.val_injective.injOn]
  exact linearIndependent b M

lemma span_range_toSubmodule [IsBasisOn b M] :
    Submodule.span R (Set.range (toSubmodule b M)) = ⊤ := by
  apply Submodule.map_injective_of_injective M.subtype_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  conv_rhs => rw [← span_range_eq b M]
  congr
  ext
  simp

/-- Any `R`-basis of `V` is a basis on the maximal submodule. -/
instance (b : Basis ι R V) : IsBasisOn b (⊤ : Submodule R V) where
  linearIndependent' := b.linearIndependent
  span_range_eq' := b.span_eq

/-- Any `K`-basis of `V` is an `R`-basis of the `R`-submodule it generates. -/
instance (b : Basis ι K V) [FaithfulSMul R K] : IsBasisOn b (Submodule.span R (Set.range b)) where
  linearIndependent' := b.linearIndependent.restrict_scalars' R
  span_range_eq' := rfl

/-- Any `R`-basis of `M` is a basis on `M` viewed as a family of elements in `V`. -/
instance (b : Basis ι R M) : IsBasisOn (Subtype.val ∘ b) M where
  linearIndependent' :=
    (M.subtype.linearIndependent_iff_of_injOn M.subtype_injective.injOn).mpr b.linearIndependent
  span_range_eq' := by
    conv_rhs => rw [← Submodule.range_subtype M, ← Submodule.map_top M.subtype]
    rw [Set.range_comp, ← M.coe_subtype, ← Submodule.map_span M.subtype, b.span_eq]

end IsBasisOn

open IsBasisOn

/-- From a family that is a basis, we can extract a basis of the submodule. -/
noncomputable def Basis.ofIsBasisOn (b : ι → V) (M : Submodule R V) [IsBasisOn b M] :
    Basis ι R M :=
  Basis.mk (linearIndependent_toSubmodule b M) (by rw [span_range_toSubmodule])

@[simp]
lemma Basis.ofIsBasisOn_apply (b : ι → V) (M : Submodule R V) [IsBasisOn b M] (i : ι) :
    ofIsBasisOn b M i = b i := by
  simp [ofIsBasisOn]

/-- A family of elements of `V` is a basis on `M` in the sense of `IsBasisOn` if and only if
there exists a basis of `M` that agrees with `b`. -/
lemma IsBasisOn.iff_exists_basis (b : ι → V) (M : Submodule R V) :
    IsBasisOn b M ↔ ∃ (bM : Basis ι R M), ∀ i, bM i = b i := by
  refine ⟨fun hb ↦ ⟨.ofIsBasisOn b M, by simp⟩, fun h ↦ ?_⟩
  obtain ⟨bM, h⟩ := h
  convert inferInstanceAs <| IsBasisOn (Subtype.val ∘ bM) M
  ext
  simp [h]
