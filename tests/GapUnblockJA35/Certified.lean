import GapUnblockJA35.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA35.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA35 "article.tex" using GapUnblockJA35.Proofs
