import GapUnblockJA65.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA65.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA65 "article.tex" using GapUnblockJA65.Proofs
