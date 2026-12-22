import GapUnblockJA50.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA50.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA50 "article.tex" using GapUnblockJA50.Proofs
