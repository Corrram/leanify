import GapUnblockJA60.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA60.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA60 "article.tex" using GapUnblockJA60.Proofs
