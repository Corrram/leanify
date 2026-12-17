import GapUnblockJA72.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA72.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA72 "article.tex" using GapUnblockJA72.Proofs
