import GapUnblockJA33.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA33.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA33 "article.tex" using GapUnblockJA33.Proofs
