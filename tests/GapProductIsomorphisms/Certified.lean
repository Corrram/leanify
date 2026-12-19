import GapProductIsomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapProductIsomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapProductIsomorphisms "article.tex" using GapProductIsomorphisms.Proofs
