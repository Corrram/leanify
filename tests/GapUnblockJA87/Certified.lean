import GapUnblockJA87.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA87.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA87 "article.tex" using GapUnblockJA87.Proofs
