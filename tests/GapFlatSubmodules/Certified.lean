import GapFlatSubmodules.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFlatSubmodules.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFlatSubmodules "article.tex" using GapFlatSubmodules.Proofs
