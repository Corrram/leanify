import GapUnblockJA69.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA69.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA69 "article.tex" using GapUnblockJA69.Proofs
