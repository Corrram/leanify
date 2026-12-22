import GapUnblockJA11.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA11.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA11 "article.tex" using GapUnblockJA11.Proofs
