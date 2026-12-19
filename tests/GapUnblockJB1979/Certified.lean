import GapUnblockJB1979.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1979.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1979 "article.tex" using GapUnblockJB1979.Proofs
