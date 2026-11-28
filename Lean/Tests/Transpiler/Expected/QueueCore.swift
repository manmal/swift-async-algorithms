enum QueueCore<Element> {
  struct Waiter {
    var identifier: Int
    var label: String
  }

  static func firstOrNone(_ elements: [Element]) -> Element? {
    if let head = elements.first {
      return .some(head)
    } else {
      return .none
    }
  }

  static func dropHead(_ elements: [Element]) -> [Element] {
    if let _ = elements.first {
      let tail = Array(elements.dropFirst())
      return tail
    } else {
      return []
    }
  }

  static func keepAll(_ elements: [Element]) -> [Element] {
    if let _ = elements.first {
      let other = elements
      return other
    } else {
      return []
    }
  }

  static func remaining(_ waiters: [QueueCore<Never>.Waiter], _ identifier: Int) -> [QueueCore<Never>.Waiter] {
    return waiters.filter { waiter in !(waiter.identifier == identifier) }
  }

  static func labelled(_ waiters: [QueueCore<Never>.Waiter], _ label: String) -> [QueueCore<Never>.Waiter] {
    return waiters.filter { waiter in waiter.label == label }
  }

  static func total(_ first: [Element], _ second: [Element]) -> Int {
    return (first + second).count
  }

  static func enqueue(_ elements: [Element], _ element: Element) -> [Element] {
    return elements + [element]
  }

  static func push(_ elements: [Element], _ first: Element, _ second: Element) -> [Element] {
    return [first, second] + elements
  }

  static func hasElements(_ elements: [Element]) -> Bool {
    return !elements.isEmpty
  }

  static func pick(_ elements: [Element], _ fallback: Element) -> Element {
    switch firstOrNone(elements) {
    case .some(let element):
      return element
    case .none:
      return fallback
    }
  }

  static func countOf(_ waiters: [QueueCore<Never>.Waiter], _ identifier: Int) -> Int {
    return remaining(waiters, identifier).count + 0
  }
}

extension QueueCore.Waiter: Sendable {}
