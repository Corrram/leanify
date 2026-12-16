import GapRulesJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRulesJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRulesJC2 "article.tex" using GapRulesJC2.Proofs
