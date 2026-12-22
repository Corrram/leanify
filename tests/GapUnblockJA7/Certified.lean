import GapUnblockJA7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA7 "article.tex" using GapUnblockJA7.Proofs
