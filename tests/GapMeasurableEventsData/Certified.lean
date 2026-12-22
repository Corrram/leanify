import GapMeasurableEventsData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMeasurableEventsData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMeasurableEventsData "article.tex" using GapMeasurableEventsData.Proofs
