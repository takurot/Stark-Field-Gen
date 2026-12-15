import StarkFieldGen.Field.BabyBearExtension

namespace StarkFieldGen.BabyBear.BinomialPowers

open Polynomial

local instance : Fact p.Prime := ⟨p_prime⟩

variable {d w : ℕ}

abbrev Words (d : ℕ) := Vector ℕ d

private theorem getOfFn {α : Type} (f : Fin d → α) (i : Fin d) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  rw [Vector.getElem_ofFn]

private def productTerm (a b : Words d) (w : ℕ) (i j k : Fin d) : ℕ :=
  let power := i.val + j.val
  if k.val = power % d then (a.get i) * (b.get j) * w ^ (power / d) else 0

def mul (w : ℕ) (a b : Words d) : Words d :=
  Vector.ofFn fun k => (∑ i : Fin d, ∑ j : Fin d, productTerm a b w i j k) % p

def single (i : Fin d) (c : ℕ) : Words d :=
  Vector.ofFn fun j => if j = i then c else 0

noncomputable def eval (a : Words d) : BinomialField d w :=
  ∑ i : Fin d, algebraMap Base (BinomialField d w) ((a.get i) : Base) * AdjoinRoot.root (binomial d w) ^ i.val

theorem eval_single (i : Fin d) (c : ℕ) :
    eval (w := w) (single i c) = twoAdicTerm d w c i.val := by
  classical
  simp only [eval, single, twoAdicTerm, getOfFn]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

private theorem rotateSums {E : Type} [AddCommMonoid E] (term : Fin d → Fin d → Fin d → E) :
    (∑ k, ∑ i, ∑ j, term k i j) = ∑ i, ∑ j, ∑ k, term k i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem eval_productTerm (hd : 0 < d) (a b : Words d) (i j : Fin d) :
    (∑ k : Fin d, algebraMap Base (BinomialField d w) (productTerm a b w i j k : Base) *
        AdjoinRoot.root (binomial d w) ^ k.val) =
      (algebraMap Base (BinomialField d w) ((a.get i) : Base) * AdjoinRoot.root (binomial d w) ^ i.val) *
      (algebraMap Base (BinomialField d w) ((b.get j) : Base) * AdjoinRoot.root (binomial d w) ^ j.val) := by
  classical
  let k : Fin d := ⟨(i.val + j.val) % d, Nat.mod_lt _ hd⟩
  rw [Finset.sum_eq_single k]
  · have hval : k.val = (i.val + j.val) % d := rfl
    simp only [productTerm, hval, ite_true, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    rw [← binomial_root_pow d w, ← pow_mul, mul_assoc, ← pow_add, Nat.div_add_mod]
    rw [pow_add]
    ac_rfl
  · intro j' _ hj'
    have hn : j'.val ≠ (i.val + j.val) % d := fun he => hj' (Fin.ext he)
    simp [productTerm, hn]
  · simp

theorem eval_mul (hd : 0 < d) (a b : Words d) :
    eval (w := w) (mul w a b) = eval (w := w) a * eval (w := w) b := by
  simp only [eval, mul, getOfFn, ZMod.natCast_mod, Nat.cast_sum, map_sum, Finset.sum_mul]
  rw [rotateSums (fun k i j =>
    algebraMap Base (BinomialField d w) (productTerm a b w i j k : Base) *
      AdjoinRoot.root (binomial d w) ^ k.val)]
  simp only [eval_productTerm hd, Finset.mul_sum]

theorem eval_eq_coefficient (hd : 0 < d) {a b : Words d}
    (h : eval (w := w) a = eval (w := w) b) (i : Fin d) : (a.get i) % p = (b.get i) % p := by
  let powers : PowerBasis Base (BinomialField d w) :=
    AdjoinRoot.powerBasis' (show (binomial d w).Monic from monic_X_pow_sub_C (w : Base) hd.ne')
  have hdim : powers.dim = d := natDegree_X_pow_sub_C
  let basis := powers.basis.reindex (finCongr hdim)
  have hb (j : Fin d) : basis j = AdjoinRoot.root (binomial d w) ^ j.val := by
    rw [Module.Basis.reindex_apply, powers.basis_eq_pow]
    rfl
  have hex (words : Words d) : eval (w := w) words = ∑ j, ((words.get j) : Base) • basis j := by
    unfold eval
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb]
    exact (Algebra.smul_def ((words.get j : ℕ) : Base) _).symm
  rw [hex a, hex b] at h
  have he := congrArg (fun x => basis.repr x i) h
  rw [Module.Basis.repr_sum_self, Module.Basis.repr_sum_self] at he
  exact (ZMod.natCast_eq_natCast_iff' (a.get i) (b.get i) p).mp he

end StarkFieldGen.BabyBear.BinomialPowers
