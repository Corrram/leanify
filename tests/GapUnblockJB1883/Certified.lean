import GapUnblockJB1883.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1883.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1883 "article.tex" using GapUnblockJB1883.Proofs
