import GapUnblockJA26.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA26.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA26 "article.tex" using GapUnblockJA26.Proofs
