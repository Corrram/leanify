import GapUnblockJA57.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA57.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA57 "article.tex" using GapUnblockJA57.Proofs
