import GapUnblockJB1332.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1332.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1332 "article.tex" using GapUnblockJB1332.Proofs
