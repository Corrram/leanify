import GapUnblockJB390.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB390.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB390 "article.tex" using GapUnblockJB390.Proofs
