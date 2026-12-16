import GapUnblockJA2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA2 "article.tex" using GapUnblockJA2.Proofs
