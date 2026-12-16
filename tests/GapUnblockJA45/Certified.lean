import GapUnblockJA45.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA45.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA45 "article.tex" using GapUnblockJA45.Proofs
