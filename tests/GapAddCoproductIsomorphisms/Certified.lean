import GapAddCoproductIsomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAddCoproductIsomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAddCoproductIsomorphisms "article.tex" using GapAddCoproductIsomorphisms.Proofs
