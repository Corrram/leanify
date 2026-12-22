import GapUnblockJB1255.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1255.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1255 "article.tex" using GapUnblockJB1255.Proofs
