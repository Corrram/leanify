import GapLocalModuleIsomorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalModuleIsomorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalModuleIsomorphisms "article.tex" using GapLocalModuleIsomorphisms.Proofs
