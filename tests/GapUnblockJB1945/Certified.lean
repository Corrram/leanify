import GapUnblockJB1945.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1945.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1945 "article.tex" using GapUnblockJB1945.Proofs
