import GapUnblockJA21.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA21.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA21 "article.tex" using GapUnblockJA21.Proofs
