import GapUnblockJA20.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA20.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA20 "article.tex" using GapUnblockJA20.Proofs
