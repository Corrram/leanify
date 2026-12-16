import GapUnblockJA13.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA13.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA13 "article.tex" using GapUnblockJA13.Proofs
